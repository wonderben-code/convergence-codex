import Mathlib

/-!
# The invariant trilinear forms of Mₙ: the six trace monomials (L7, degree three)

`R8KnownGivesPairing` proved that the only linear functional every matching fixes is the trace
(degree one). `L7L21InvariantPairing` proved that the invariant bilinear forms are
α·tr(XY) + β·tr(X)·tr(Y) (degree two). Here is the next degree.

**Main theorem, `invariant_trilinear_classification`.** For n ≥ 3, in characteristic zero, a
trilinear form T on Mₙ(K) that is invariant under every matching, in the infinitesimal form
T([A,X],Y,Z) + T(X,[A,Y],Z) + T(X,Y,[A,Z]) = 0, is a linear combination of the six trace monomials

  tr(XYZ), tr(XZY), tr(XY)·tr(Z), tr(XZ)·tr(Y), tr(YZ)·tr(X), tr(X)·tr(Y)·tr(Z),

one for each permutation of three letters. `trace_monomials_independent` shows that for n ≥ 3 the
six are linearly independent, so the coefficients are unique. `trace_monomials_dependent_two` shows
the bound is sharp for that: at n = 2 the six satisfy one linear relation. The classification itself
at n = 2 (that the six still span) is not proved here; it is proved in `L7DegreeThreeAtTwo`
(`invariant_trilinear_classification_two`).

So what every matching fixes is machine-checked at orders one, two and three: the trace, and the
products of traces of words built from it. This is the First Fundamental Theorem for matrices at
degree three. The general degree k is proved for k ≤ n in `L7DegreeFourInvariants`
(`invariant_multilinear_classification`); for k ≥ 4 the case n < k remains cited.

The proof works on matrix units, as in the bilinear file.
1. Invariance under A = E_pq gives one linear relation among the values
   u(i₁,j₁,i₂,j₂,i₃,j₃) = D(E_{i₁j₁}, E_{i₂j₂}, E_{i₃j₃}) (`unit_relation`).
2. Diagonal matchings (p = q) give the weight condition: u vanishes unless the row indices are a
   rearrangement of the column indices (`weight_zero`).
3. An invariant form that vanishes on the six reference triples with column indices (0,1,2) vanishes
   identically (`eq_zero_of_reference`): the weight condition kills every other row pattern over
   those columns, and three applications of the relation move the columns (0,1,2) to arbitrary
   (a,b,c), one column at a time.
4. The six monomials are invariant, and their values on the six reference triples are the identity
   matrix. Subtracting the right combination from T leaves a form that step 3 kills.

Genuine Mathlib proofs; no `sorry`, no `native_decide`, no new axioms. Characteristic zero; n ≥ 3.
-/

open Matrix

namespace ChainTheory.Trilinear

variable {K : Type*} [Field K] [CharZero K] {n : ℕ}

local notation "M" => Matrix (Fin n) (Fin n) K

/-! ## Matrix units -/

omit [CharZero K] in
/-- Product of matrix units. -/
lemma su (a b c d : Fin n) :
    single a b (1 : K) * single c d 1 = if b = c then single a d 1 else 0 := by
  split_ifs with h
  · subst h; rw [single_mul_single_same, one_mul]
  · simp [h]

omit [CharZero K] in
/-- Trace of a matrix unit. -/
lemma tr_single (a b : Fin n) : (single a b (1 : K)).trace = if a = b then 1 else 0 := by
  split_ifs with h
  · subst h; simp
  · simp [h]

omit [CharZero K] in
/-- The matching E_pq applied to a matrix unit: [E_pq, E_ij] = δ_qi E_pj − δ_jp E_iq. -/
lemma comm_unit (p q i j : Fin n) :
    single p q (1 : K) * single i j 1 - single i j 1 * single p q 1
      = (if q = i then (1 : K) else 0) • single p j (1 : K)
        - (if j = p then (1 : K) else 0) • single i q (1 : K) := by
  rw [su, su]
  split_ifs <;> simp

omit [CharZero K] in
/-- Linearity on matrix units: g X = Σᵢⱼ Xᵢⱼ • g(Eᵢⱼ). -/
lemma lin_expand {N : Type*} [AddCommGroup N] [Module K N] (g : M →ₗ[K] N) (X : M) :
    g X = ∑ i, ∑ j, X i j • g (single i j (1 : K)) := by
  conv_lhs => rw [matrix_eq_sum_single X]
  simp only [map_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [show single i j (X i j) = X i j • single i j (1 : K) by
    rw [smul_single, smul_eq_mul, mul_one], map_smul]

omit [CharZero K] in
/-- A linear map that vanishes on every matrix unit is zero. -/
lemma eq_zero_of_units {N : Type*} [AddCommGroup N] [Module K N] (g : M →ₗ[K] N)
    (h : ∀ i j, g (single i j (1 : K)) = 0) : g = 0 := by
  ext X
  rw [lin_expand g X]
  simp [h]

/-! ## Invariance and the relation on matrix units -/

/-- The values on matrix units, u(i₁,j₁,i₂,j₂,i₃,j₃) = D(E_{i₁j₁}, E_{i₂j₂}, E_{i₃j₃}). -/
def unitVal (D : M →ₗ[K] M →ₗ[K] M →ₗ[K] K) (i₁ j₁ i₂ j₂ i₃ j₃ : Fin n) : K :=
  D (single i₁ j₁ (1 : K)) (single i₂ j₂ 1) (single i₃ j₃ 1)

/-- Invariance under every matching, in infinitesimal form. -/
def IsInvariant (D : M →ₗ[K] M →ₗ[K] M →ₗ[K] K) : Prop :=
  ∀ A X Y Z : M, D (A * X - X * A) Y Z + D X (A * Y - Y * A) Z + D X Y (A * Z - Z * A) = 0

omit [CharZero K] in
/-- A trilinear form that vanishes on all triples of matrix units is zero. -/
lemma eq_zero_of_unitVal {D : M →ₗ[K] M →ₗ[K] M →ₗ[K] K}
    (h : ∀ i₁ j₁ i₂ j₂ i₃ j₃, unitVal D i₁ j₁ i₂ j₂ i₃ j₃ = 0) : D = 0 :=
  eq_zero_of_units D fun i₁ j₁ =>
    eq_zero_of_units _ fun i₂ j₂ =>
      eq_zero_of_units _ fun i₃ j₃ => h i₁ j₁ i₂ j₂ i₃ j₃

omit [CharZero K] in
/-- The invariance relation on matrix units, from the matching A = E_pq. -/
lemma unit_relation {D : M →ₗ[K] M →ₗ[K] M →ₗ[K] K} (hD : IsInvariant D)
    (p q i₁ j₁ i₂ j₂ i₃ j₃ : Fin n) :
    (if q = i₁ then unitVal D p j₁ i₂ j₂ i₃ j₃ else (0 : K))
      - (if j₁ = p then unitVal D i₁ q i₂ j₂ i₃ j₃ else 0)
      + (if q = i₂ then unitVal D i₁ j₁ p j₂ i₃ j₃ else 0)
      - (if j₂ = p then unitVal D i₁ j₁ i₂ q i₃ j₃ else 0)
      + (if q = i₃ then unitVal D i₁ j₁ i₂ j₂ p j₃ else 0)
      - (if j₃ = p then unitVal D i₁ j₁ i₂ j₂ i₃ q else 0) = (0 : K) := by
  have h := hD (single p q 1) (single i₁ j₁ 1) (single i₂ j₂ 1) (single i₃ j₃ 1)
  rw [comm_unit, comm_unit, comm_unit] at h
  simp only [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul, ite_mul,
    one_mul, zero_mul] at h
  unfold unitVal
  linear_combination h

omit [CharZero K] in
/-- Diagonal matchings: (number of row indices equal to p − number of column indices equal to p)
times u vanishes. -/
lemma diag_relation {D : M →ₗ[K] M →ₗ[K] M →ₗ[K] K} (hD : IsInvariant D)
    (i₁ j₁ i₂ j₂ i₃ j₃ p : Fin n) :
    ((if p = i₁ then 1 else 0) - (if j₁ = p then 1 else 0)
      + (if p = i₂ then 1 else 0) - (if j₂ = p then 1 else 0)
      + (if p = i₃ then 1 else 0) - (if j₃ = p then 1 else 0) : K)
      * unitVal D i₁ j₁ i₂ j₂ i₃ j₃ = 0 := by
  have r := unit_relation hD p p i₁ j₁ i₂ j₂ i₃ j₃
  split_ifs at r ⊢ <;> subst_vars <;> linear_combination r

omit [CharZero K] in
/-- The weight condition: u vanishes whenever some diagonal matching has a non-zero coefficient. -/
lemma weight_zero {D : M →ₗ[K] M →ₗ[K] M →ₗ[K] K} (hD : IsInvariant D)
    (i₁ j₁ i₂ j₂ i₃ j₃ p : Fin n)
    (hp : ((if p = i₁ then 1 else 0) - (if j₁ = p then 1 else 0)
      + (if p = i₂ then 1 else 0) - (if j₂ = p then 1 else 0)
      + (if p = i₃ then 1 else 0) - (if j₃ = p then 1 else 0) : K) ≠ 0) :
    unitVal D i₁ j₁ i₂ j₂ i₃ j₃ = 0 :=
  (mul_eq_zero.mp (diag_relation hD i₁ j₁ i₂ j₂ i₃ j₃ p)).resolve_left hp

/-! ## The vanishing lemma -/

/-- An invariant trilinear form that vanishes on the six reference triples, those with column
indices (a₀,a₁,a₂) and row indices a rearrangement of them, vanishes identically. -/
theorem eq_zero_of_reference {D : M →ₗ[K] M →ₗ[K] M →ₗ[K] K} (hD : IsInvariant D)
    {a₀ a₁ a₂ : Fin n} (h01 : a₀ ≠ a₁) (h02 : a₀ ≠ a₂) (h12 : a₁ ≠ a₂)
    (hP1 : unitVal D a₂ a₀ a₀ a₁ a₁ a₂ = 0) (hP2 : unitVal D a₁ a₀ a₂ a₁ a₀ a₂ = 0)
    (hP3 : unitVal D a₁ a₀ a₀ a₁ a₂ a₂ = 0) (hP4 : unitVal D a₂ a₀ a₁ a₁ a₀ a₂ = 0)
    (hP5 : unitVal D a₀ a₀ a₂ a₁ a₁ a₂ = 0) (hP6 : unitVal D a₀ a₀ a₁ a₁ a₂ a₂ = 0) :
    D = 0 := by
  have h10 : a₁ ≠ a₀ := Ne.symm h01
  have h20 : a₂ ≠ a₀ := Ne.symm h02
  have h21 : a₂ ≠ a₁ := Ne.symm h12
  -- over the reference columns, every row pattern vanishes
  have H0 : ∀ i₁ i₂ i₃ : Fin n, unitVal D i₁ a₀ i₂ a₁ i₃ a₂ = 0 := by
    intro i₁ i₂ i₃
    by_cases e1 : i₁ = a₀ ∨ i₁ = a₁ ∨ i₁ = a₂
    swap
    · obtain ⟨n0, n12⟩ := not_or.mp e1
      obtain ⟨n1, n2⟩ := not_or.mp n12
      refine weight_zero hD _ _ _ _ _ _ i₁ ?_
      simp only [if_true, if_neg (Ne.symm n0), if_neg (Ne.symm n1), if_neg (Ne.symm n2)]
      split_ifs <;> norm_num
    by_cases e2 : i₂ = a₀ ∨ i₂ = a₁ ∨ i₂ = a₂
    swap
    · obtain ⟨n0, n12⟩ := not_or.mp e2
      obtain ⟨n1, n2⟩ := not_or.mp n12
      refine weight_zero hD _ _ _ _ _ _ i₂ ?_
      simp only [if_true, if_neg (Ne.symm n0), if_neg (Ne.symm n1), if_neg (Ne.symm n2)]
      split_ifs <;> norm_num
    by_cases e3 : i₃ = a₀ ∨ i₃ = a₁ ∨ i₃ = a₂
    swap
    · obtain ⟨n0, n12⟩ := not_or.mp e3
      obtain ⟨n1, n2⟩ := not_or.mp n12
      refine weight_zero hD _ _ _ _ _ _ i₃ ?_
      simp only [if_true, if_neg (Ne.symm n0), if_neg (Ne.symm n1), if_neg (Ne.symm n2)]
      split_ifs <;> norm_num
    rcases e1 with e1 | e1 | e1 <;> rcases e2 with e2 | e2 | e2 <;>
      rcases e3 with e3 | e3 | e3 <;> rw [e1, e2, e3] <;>
      first
        | assumption
        | (refine weight_zero hD _ _ _ _ _ _ a₀ ?_
           norm_num [h01, h02, h12, h10, h20, h21]
           done)
        | (refine weight_zero hD _ _ _ _ _ _ a₁ ?_
           norm_num [h01, h02, h12, h10, h20, h21])
  -- move the first column
  have S1 : ∀ a i₁ i₂ i₃ : Fin n, unitVal D i₁ a i₂ a₁ i₃ a₂ = 0 := by
    intro a i₁ i₂ i₃
    have r := unit_relation hD a₀ a i₁ a₀ i₂ a₁ i₃ a₂
    simpa [H0, h10, h20] using r
  -- move the second column
  have S2 : ∀ a b i₁ i₂ i₃ : Fin n, unitVal D i₁ a i₂ b i₃ a₂ = 0 := by
    intro a b i₁ i₂ i₃
    have r := unit_relation hD a₁ b i₁ a i₂ a₁ i₃ a₂
    simpa [S1, h21] using r
  -- move the third column
  have S3 : ∀ a b c i₁ i₂ i₃ : Fin n, unitVal D i₁ a i₂ b i₃ c = 0 := by
    intro a b c i₁ i₂ i₃
    have r := unit_relation hD a₂ c i₁ a i₂ b i₃ a₂
    simpa [S2] using r
  exact eq_zero_of_unitVal fun i₁ j₁ i₂ j₂ i₃ j₃ => S3 j₁ j₂ j₃ i₁ i₂ i₃

/-! ## The six trace monomials -/

/-- The linear combination of the six trace monomials, as a trilinear form. -/
def monomials (c₁ c₂ c₃ c₄ c₅ c₆ : K) : M →ₗ[K] M →ₗ[K] M →ₗ[K] K :=
  LinearMap.mk₂ K
    (fun X Y =>
      ({ toFun := fun Z => c₁ * (X * Y * Z).trace + c₂ * (X * Z * Y).trace
            + c₃ * ((X * Y).trace * Z.trace) + c₄ * ((X * Z).trace * Y.trace)
            + c₅ * ((Y * Z).trace * X.trace) + c₆ * (X.trace * Y.trace * Z.trace)
         map_add' := fun Z Z' => by
           simp only [mul_add, add_mul, trace_add]; ring
         map_smul' := fun c Z => by
           simp only [mul_smul_comm, smul_mul_assoc, trace_smul, smul_eq_mul, RingHom.id_apply]
           ring } : M →ₗ[K] K))
    (fun X X' Y => by
      ext Z
      simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply, add_mul, trace_add]
      ring)
    (fun c X Y => by
      ext Z
      simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, smul_mul_assoc,
        trace_smul, smul_eq_mul]
      ring)
    (fun X Y Y' => by
      ext Z
      simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply, mul_add, add_mul,
        trace_add]
      ring)
    (fun c X Y => by
      ext Z
      simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, mul_smul_comm,
        smul_mul_assoc, trace_smul, smul_eq_mul]
      ring)

omit [CharZero K] in
@[simp]
lemma monomials_apply (c₁ c₂ c₃ c₄ c₅ c₆ : K) (X Y Z : M) :
    monomials c₁ c₂ c₃ c₄ c₅ c₆ X Y Z
      = c₁ * (X * Y * Z).trace + c₂ * (X * Z * Y).trace
        + c₃ * ((X * Y).trace * Z.trace) + c₄ * ((X * Z).trace * Y.trace)
        + c₅ * ((Y * Z).trace * X.trace) + c₆ * (X.trace * Y.trace * Z.trace) := rfl

omit [CharZero K] in
/-- tr([A,X]) = 0. -/
lemma tr_comm1 (A X : M) : (A * X - X * A).trace = 0 := by
  rw [trace_sub, trace_mul_comm, sub_self]

omit [CharZero K] in
/-- tr([A,X]Y) + tr(X[A,Y]) = 0. -/
lemma tr_comm2 (A X Y : M) :
    ((A * X - X * A) * Y).trace + (X * (A * Y - Y * A)).trace = 0 := by
  have h : (A * (X * Y)).trace = (X * (Y * A)).trace := by
    rw [trace_mul_comm, mul_assoc]
  simp only [sub_mul, mul_sub, trace_sub, mul_assoc]
  rw [h]
  ring

omit [CharZero K] in
/-- tr([A,X]YZ) + tr(X[A,Y]Z) + tr(XY[A,Z]) = 0. -/
lemma tr_comm3 (A X Y Z : M) :
    ((A * X - X * A) * Y * Z).trace + (X * (A * Y - Y * A) * Z).trace
      + (X * Y * (A * Z - Z * A)).trace = 0 := by
  have h : (A * (X * (Y * Z))).trace = (X * (Y * (Z * A))).trace := by
    rw [trace_mul_comm]
    simp only [mul_assoc]
  simp only [sub_mul, mul_sub, trace_sub, mul_assoc]
  rw [h]
  ring

omit [CharZero K] in
/-- Every combination of the six trace monomials is invariant. -/
lemma monomials_isInvariant (c₁ c₂ c₃ c₄ c₅ c₆ : K) :
    IsInvariant (monomials c₁ c₂ c₃ c₄ c₅ c₆ : M →ₗ[K] M →ₗ[K] M →ₗ[K] K) := by
  intro A X Y Z
  simp only [monomials_apply]
  linear_combination c₁ * tr_comm3 A X Y Z + c₂ * tr_comm3 A X Z Y
    + c₃ * (tr_comm2 A X Y * Z.trace + (X * Y).trace * tr_comm1 A Z)
    + c₄ * (tr_comm2 A X Z * Y.trace + (X * Z).trace * tr_comm1 A Y)
    + c₅ * (tr_comm2 A Y Z * X.trace + (Y * Z).trace * tr_comm1 A X)
    + c₆ * (tr_comm1 A X * Y.trace * Z.trace + X.trace * tr_comm1 A Y * Z.trace
      + X.trace * Y.trace * tr_comm1 A Z)

omit [CharZero K] in
/-- The difference of two invariant forms is invariant. -/
lemma IsInvariant.sub {T S : M →ₗ[K] M →ₗ[K] M →ₗ[K] K} (hT : IsInvariant T)
    (hS : IsInvariant S) : IsInvariant (T - S) := by
  intro A X Y Z
  simp only [LinearMap.sub_apply]
  linear_combination hT A X Y Z - hS A X Y Z

/-! ## The classification -/

section Classification

variable (hn : 3 ≤ n)
include hn

set_option linter.unusedSimpArgs false in
/-- **The classification at degree three.** For n ≥ 3 (characteristic zero), a trilinear form on
Mₙ(K) invariant under every matching is a linear combination of the six trace monomials. -/
theorem invariant_trilinear_classification (T : M →ₗ[K] M →ₗ[K] M →ₗ[K] K)
    (hT : IsInvariant T) :
    ∃ c₁ c₂ c₃ c₄ c₅ c₆ : K, ∀ X Y Z : M,
      T X Y Z = c₁ * (X * Y * Z).trace + c₂ * (X * Z * Y).trace
        + c₃ * ((X * Y).trace * Z.trace) + c₄ * ((X * Z).trace * Y.trace)
        + c₅ * ((Y * Z).trace * X.trace) + c₆ * (X.trace * Y.trace * Z.trace) := by
  let a₀ : Fin n := ⟨0, by omega⟩
  let a₁ : Fin n := ⟨1, by omega⟩
  let a₂ : Fin n := ⟨2, by omega⟩
  have h01 : a₀ ≠ a₁ := by simp [a₀, a₁, Fin.ext_iff]
  have h02 : a₀ ≠ a₂ := by simp [a₀, a₂, Fin.ext_iff]
  have h12 : a₁ ≠ a₂ := by simp [a₁, a₂, Fin.ext_iff]
  have h10 : a₁ ≠ a₀ := Ne.symm h01
  have h20 : a₂ ≠ a₀ := Ne.symm h02
  have h21 : a₂ ≠ a₁ := Ne.symm h12
  refine ⟨unitVal T a₂ a₀ a₀ a₁ a₁ a₂, unitVal T a₁ a₀ a₂ a₁ a₀ a₂, unitVal T a₁ a₀ a₀ a₁ a₂ a₂,
    unitVal T a₂ a₀ a₁ a₁ a₀ a₂, unitVal T a₀ a₀ a₂ a₁ a₁ a₂, unitVal T a₀ a₀ a₁ a₁ a₂ a₂, ?_⟩
  have hD : IsInvariant (T - monomials (unitVal T a₂ a₀ a₀ a₁ a₁ a₂) (unitVal T a₁ a₀ a₂ a₁ a₀ a₂)
      (unitVal T a₁ a₀ a₀ a₁ a₂ a₂) (unitVal T a₂ a₀ a₁ a₁ a₀ a₂) (unitVal T a₀ a₀ a₂ a₁ a₁ a₂)
      (unitVal T a₀ a₀ a₁ a₁ a₂ a₂)) := hT.sub (monomials_isInvariant _ _ _ _ _ _)
  have key := eq_zero_of_reference hD h01 h02 h12
    (by simp [unitVal, h01, h02, h12, h10, h20, h21])
    (by simp [unitVal, h01, h02, h12, h10, h20, h21])
    (by simp [unitVal, h01, h02, h12, h10, h20, h21])
    (by simp [unitVal, h01, h02, h12, h10, h20, h21])
    (by simp [unitVal, h01, h02, h12, h10, h20, h21])
    (by simp [unitVal, h01, h02, h12, h10, h20, h21])
  intro X Y Z
  have h := congrArg (fun F : M →ₗ[K] M →ₗ[K] M →ₗ[K] K => F X Y Z) key
  simp only [LinearMap.sub_apply, LinearMap.zero_apply, monomials_apply] at h
  linear_combination h

set_option linter.unusedSimpArgs false in
omit [CharZero K] in
/-- **Independence.** For n ≥ 3 the six trace monomials are linearly independent: a combination
that vanishes identically has all six coefficients zero. So the coefficients in the classification
are unique. -/
theorem trace_monomials_independent (c₁ c₂ c₃ c₄ c₅ c₆ : K)
    (h : ∀ X Y Z : M, c₁ * (X * Y * Z).trace + c₂ * (X * Z * Y).trace
        + c₃ * ((X * Y).trace * Z.trace) + c₄ * ((X * Z).trace * Y.trace)
        + c₅ * ((Y * Z).trace * X.trace) + c₆ * (X.trace * Y.trace * Z.trace) = 0) :
    c₁ = 0 ∧ c₂ = 0 ∧ c₃ = 0 ∧ c₄ = 0 ∧ c₅ = 0 ∧ c₆ = 0 := by
  let a₀ : Fin n := ⟨0, by omega⟩
  let a₁ : Fin n := ⟨1, by omega⟩
  let a₂ : Fin n := ⟨2, by omega⟩
  have h01 : a₀ ≠ a₁ := by simp [a₀, a₁, Fin.ext_iff]
  have h02 : a₀ ≠ a₂ := by simp [a₀, a₂, Fin.ext_iff]
  have h12 : a₁ ≠ a₂ := by simp [a₁, a₂, Fin.ext_iff]
  have h10 : a₁ ≠ a₀ := Ne.symm h01
  have h20 : a₂ ≠ a₀ := Ne.symm h02
  have h21 : a₂ ≠ a₁ := Ne.symm h12
  have e1 := h (single a₂ a₀ 1) (single a₀ a₁ 1) (single a₁ a₂ 1)
  have e2 := h (single a₁ a₀ 1) (single a₂ a₁ 1) (single a₀ a₂ 1)
  have e3 := h (single a₁ a₀ 1) (single a₀ a₁ 1) (single a₂ a₂ 1)
  have e4 := h (single a₂ a₀ 1) (single a₁ a₁ 1) (single a₀ a₂ 1)
  have e5 := h (single a₀ a₀ 1) (single a₂ a₁ 1) (single a₁ a₂ 1)
  have e6 := h (single a₀ a₀ 1) (single a₁ a₁ 1) (single a₂ a₂ 1)
  exact ⟨by simpa [h01, h02, h12, h10, h20, h21] using e1,
    by simpa [h01, h02, h12, h10, h20, h21] using e2,
    by simpa [h01, h02, h12, h10, h20, h21] using e3,
    by simpa [h01, h02, h12, h10, h20, h21] using e4,
    by simpa [h01, h02, h12, h10, h20, h21] using e5,
    by simpa [h01, h02, h12, h10, h20, h21] using e6⟩

end Classification

/-! ## Why n ≥ 3: the relation at n = 2 -/

omit [CharZero K] in
/-- **The bound n ≥ 3 is sharp for independence.** On 2 × 2 matrices the six trace monomials satisfy
one linear relation, the signed sum over the six permutations (the polarised Cayley–Hamilton
identity). So at n = 2 the coefficients in a classification could not be unique. -/
theorem trace_monomials_dependent_two (X Y Z : Matrix (Fin 2) (Fin 2) K) :
    (X * Y * Z).trace + (X * Z * Y).trace - (X * Y).trace * Z.trace - (X * Z).trace * Y.trace
      - (Y * Z).trace * X.trace + X.trace * Y.trace * Z.trace = 0 := by
  simp only [trace, diag_apply, mul_apply, Fin.sum_univ_two]
  ring

end ChainTheory.Trilinear
