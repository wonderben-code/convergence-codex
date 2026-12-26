import Mathlib

/-!
# Busch's theorem in finite dimension: additive assignments on effects are tr(ρE) (L21)

An *effect* is a Hermitian matrix E with 0 ≤ E ≤ 1: the general yes/no outcome of a measurement.
Busch's theorem (P. Busch, Phys. Rev. Lett. 91 (2003) 120403) says that any assignment of
probabilities to effects that is additive whenever the sum is again an effect is given by a density
matrix through the trace rule.

**Main theorem, `busch_effects_trace`.** Let `v` map effects to non-negative reals, with `v 1 = 1`
and `v (E + F) = v E + v F` whenever `E`, `F` and `E + F` are effects. Then there is a positive
semidefinite `ρ` with `tr ρ = 1` such that `v E = tr (ρ * E)` for every effect `E`.

The proof follows Busch.
1. Additivity gives `v (q • E) = q * v E` for rational `q` in [0, 1].
2. Positivity gives monotonicity, and monotonicity extends step 1 to every real `t` in [0, 1].
3. Every Hermitian `A` lies between `-c` and `c` for some `c > 0`, so `(A + c) / (2c)` is an effect.
   `L A = 2c * v ((A + c) / (2c)) - c` does not depend on `c`, is additive and real-homogeneous on
   Hermitian matrices, non-negative on positive semidefinite ones, and equals `v` on effects.
4. `L` extends to a complex-linear functional on all matrices, and every such functional is
   `X ↦ tr (ρ * X)`. Positivity of `L` makes `ρ` positive semidefinite, and `v 1 = 1` gives
   `tr ρ = 1`.

The density matrix is unique (`density_unique`, `busch_effects_trace_unique`).
`busch_effects_trace_fin` restates the theorem for `n × n` matrices with `v` valued in [0, 1]; the
upper bound is not needed, since it follows from the other premises (`IsAssignment.le_one`).

Unlike Gleason's theorem, this holds in every dimension, including dimension 2, and the proof is
elementary. The price is the premise: additivity is assumed on all effects, not only on projections.

Genuine Mathlib proofs; no `sorry`, no `native_decide`, no new axioms.
-/

open Matrix
open scoped ComplexOrder

namespace ChainTheory.Busch

variable {ι : Type*}

/-! ## Real scalars and Hermitian parts -/

/-- A real scalar acts on a complex matrix as the corresponding complex scalar. -/
lemma real_smul_eq (t : ℝ) (A : Matrix ι ι ℂ) : t • A = (t : ℂ) • A := by ext i j; simp

/-- A non-negative real multiple of a positive semidefinite matrix is positive semidefinite. -/
lemma posSemidef_real_smul {A : Matrix ι ι ℂ} (hA : A.PosSemidef) {t : ℝ} (ht : 0 ≤ t) :
    (t • A).PosSemidef := by
  rw [real_smul_eq]
  exact hA.smul (by exact_mod_cast ht)

/-- A real multiple of a Hermitian matrix is Hermitian. -/
lemma isHermitian_real_smul {A : Matrix ι ι ℂ} (hA : A.IsHermitian) (t : ℝ) :
    (t • A).IsHermitian := by
  ext i j
  have hij := hA.apply i j
  rw [conjTranspose_apply, smul_apply, smul_apply, Complex.real_smul, Complex.real_smul,
    star_mul', hij]
  simp

/-- The Hermitian part `(X + Xᴴ) / 2` of a matrix. -/
noncomputable def herm (X : Matrix ι ι ℂ) : Matrix ι ι ℂ := (1 / 2 : ℝ) • (X + Xᴴ)

lemma herm_isHermitian (X : Matrix ι ι ℂ) : (herm X).IsHermitian := by
  unfold herm
  refine isHermitian_real_smul ?_ _
  unfold IsHermitian
  rw [conjTranspose_add, conjTranspose_conjTranspose, add_comm]

lemma herm_add (X Y : Matrix ι ι ℂ) : herm (X + Y) = herm X + herm Y := by
  unfold herm
  rw [conjTranspose_add]
  module

lemma herm_real_smul (t : ℝ) (X : Matrix ι ι ℂ) : herm (t • X) = t • herm X := by
  have h : (t • X)ᴴ = t • Xᴴ := by
    ext i j
    rw [conjTranspose_apply, smul_apply, smul_apply, Complex.real_smul, Complex.real_smul,
      star_mul', conjTranspose_apply]
    simp
  unfold herm
  rw [h]
  module

lemma herm_of_isHermitian {H : Matrix ι ι ℂ} (hH : H.IsHermitian) : herm H = H := by
  unfold herm
  rw [hH.eq]
  module

lemma herm_conjTranspose (X : Matrix ι ι ℂ) : herm Xᴴ = herm X := by
  unfold herm
  rw [conjTranspose_conjTranspose, add_comm]

lemma herm_I_smul_conjTranspose (X : Matrix ι ι ℂ) :
    herm (Complex.I • Xᴴ) = -herm (Complex.I • X) := by
  unfold herm
  ext i j
  simp only [smul_apply, add_apply, conjTranspose_apply, neg_apply, Complex.real_smul,
    smul_eq_mul, star_mul', Complex.star_def, Complex.conj_I, Complex.conj_conj]
  ring

lemma herm_I_smul_of_isHermitian {H : Matrix ι ι ℂ} (hH : H.IsHermitian) :
    herm (Complex.I • H) = 0 := by
  have h := herm_I_smul_conjTranspose H
  rw [hH.eq] at h
  have h2 : (2 : ℝ) • herm (Complex.I • H) = 0 := by
    have : herm (Complex.I • H) + herm (Complex.I • H) = 0 := by
      nth_rewrite 1 [h]; exact neg_add_cancel _
    rw [← this]; module
  have h3 : herm (Complex.I • H) = (1 / 2 : ℝ) • ((2 : ℝ) • herm (Complex.I • H)) := by
    match_scalars; norm_num
  rw [h3, h2]
  module

/-! ## Effects -/

variable [DecidableEq ι]

/-- An effect: a matrix `E` with `0 ≤ E ≤ 1`, that is, `E` and `1 - E` positive semidefinite. -/
def IsEffect (E : Matrix ι ι ℂ) : Prop := E.PosSemidef ∧ (1 - E).PosSemidef

lemma isEffect_zero : IsEffect (0 : Matrix ι ι ℂ) :=
  ⟨PosSemidef.zero, by simpa using PosSemidef.one⟩

lemma isEffect_one : IsEffect (1 : Matrix ι ι ℂ) :=
  ⟨PosSemidef.one, by simpa using PosSemidef.zero⟩

/-- Anything positive below an effect is an effect. -/
lemma IsEffect.of_le {E F : Matrix ι ι ℂ} (hF : IsEffect F) (hE : E.PosSemidef)
    (hle : (F - E).PosSemidef) : IsEffect E := by
  refine ⟨hE, ?_⟩
  have h : (1 : Matrix ι ι ℂ) - E = (1 - F) + (F - E) := by abel
  rw [h]
  exact hF.2.add hle

/-- A sub-convex combination of two effects is an effect. -/
lemma IsEffect.combo {E F : Matrix ι ι ℂ} (hE : IsEffect E) (hF : IsEffect F) {s t : ℝ}
    (hs : 0 ≤ s) (ht : 0 ≤ t) (hst : s + t ≤ 1) : IsEffect (s • E + t • F) := by
  refine ⟨(posSemidef_real_smul hE.1 hs).add (posSemidef_real_smul hF.1 ht), ?_⟩
  have h : (1 : Matrix ι ι ℂ) - (s • E + t • F)
      = (1 - s - t) • (1 : Matrix ι ι ℂ) + (s • (1 - E) + t • (1 - F)) := by module
  rw [h]
  exact (posSemidef_real_smul PosSemidef.one (by linarith)).add
    ((posSemidef_real_smul hE.2 hs).add (posSemidef_real_smul hF.2 ht))

/-- A multiple of an effect by a real in [0, 1] is an effect. -/
lemma IsEffect.smul {E : Matrix ι ι ℂ} (hE : IsEffect E) {t : ℝ} (ht : 0 ≤ t) (ht1 : t ≤ 1) :
    IsEffect (t • E) := by
  refine ⟨posSemidef_real_smul hE.1 ht, ?_⟩
  have h : (1 : Matrix ι ι ℂ) - t • E = (1 - t) • (1 : Matrix ι ι ℂ) + t • (1 - E) := by module
  rw [h]
  exact (posSemidef_real_smul PosSemidef.one (by linarith)).add (posSemidef_real_smul hE.2 ht)

/-! ## Additive assignments on effects -/

/-- The premises of Busch's theorem: `v` is non-negative on effects, normalised, and additive
whenever the sum of two effects is an effect. -/
structure IsAssignment (v : Matrix ι ι ℂ → ℝ) : Prop where
  nonneg : ∀ E, IsEffect E → 0 ≤ v E
  one : v 1 = 1
  add : ∀ E F, IsEffect E → IsEffect F → IsEffect (E + F) → v (E + F) = v E + v F

namespace IsAssignment

variable {v : Matrix ι ι ℂ → ℝ} (hv : IsAssignment v)
include hv

lemma zero : v 0 = 0 := by
  have h := hv.add 0 0 isEffect_zero isEffect_zero (by simpa using isEffect_zero)
  simp only [add_zero] at h
  linarith

/-- Monotonicity: positivity and additivity give `v E ≤ v F` when `E ≤ F`. -/
lemma mono {E F : Matrix ι ι ℂ} (hF : IsEffect F) (hE : E.PosSemidef)
    (hle : (F - E).PosSemidef) : v E ≤ v F := by
  have hE' : IsEffect E := hF.of_le hE hle
  have hD : IsEffect (F - E) := hF.of_le hle (by simpa using hE)
  have h := hv.add E (F - E) hE' hD (by simpa using hF)
  rw [add_sub_cancel] at h
  have := hv.nonneg _ hD
  linarith

/-- No assignment exceeds 1 on an effect. -/
lemma le_one {E : Matrix ι ι ℂ} (hE : IsEffect E) : v E ≤ 1 := by
  have h := hv.mono isEffect_one hE.1 hE.2
  rwa [hv.one] at h

/-- Additivity over natural multiples. -/
lemma nat_smul {E : Matrix ι ι ℂ} (hE : IsEffect E) :
    ∀ k : ℕ, IsEffect ((k : ℝ) • E) → v ((k : ℝ) • E) = k * v E := by
  intro k
  induction k with
  | zero =>
    intro _
    have h0 : ((0 : ℕ) : ℝ) • E = 0 := by push_cast; module
    rw [h0, hv.zero]; simp
  | succ k ih =>
    intro hk
    have hsplit : ((k + 1 : ℕ) : ℝ) • E = (k : ℝ) • E + E := by push_cast; module
    have hkE : IsEffect ((k : ℝ) • E) := by
      refine hk.of_le (posSemidef_real_smul hE.1 (Nat.cast_nonneg k)) ?_
      rw [hsplit, add_sub_cancel_left]
      exact hE.1
    rw [hsplit] at hk ⊢
    rw [hv.add _ _ hkE hE hk, ih hkE]
    push_cast
    ring

/-- Homogeneity over rationals `k / m` in [0, 1]. -/
lemma rat_smul {E : Matrix ι ι ℂ} (hE : IsEffect E) {k m : ℕ} (hm : 0 < m) (hkm : k ≤ m) :
    v (((k : ℝ) / m) • E) = (k : ℝ) / m * v E := by
  have hm' : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hE' : IsEffect ((1 / (m : ℝ)) • E) :=
    hE.smul (by positivity) (by rw [div_le_one hm']; exact_mod_cast hm)
  have e1 : (m : ℝ) • ((1 / (m : ℝ)) • E) = E := by
    match_scalars; field_simp
  have h1 := hv.nat_smul hE' m (by rw [e1]; exact hE)
  rw [e1] at h1
  have e2 : ((k : ℝ) / m) • E = (k : ℝ) • ((1 / (m : ℝ)) • E) := by
    match_scalars; field_simp
  have hk : IsEffect ((k : ℝ) • ((1 / (m : ℝ)) • E)) := by
    rw [← e2]
    exact hE.smul (by positivity) (by rw [div_le_one hm']; exact_mod_cast hkm)
  rw [e2, hv.nat_smul hE' k hk]
  have h2 : v ((1 / (m : ℝ)) • E) = v E / m := by
    rw [h1]; field_simp
  rw [h2]; ring

/-- A lower bound from rational approximation from below. -/
lemma real_smul_lower {E : Matrix ι ι ℂ} (hE : IsEffect E) {t : ℝ} (ht : 0 ≤ t) (ht1 : t ≤ 1)
    {m : ℕ} (hm : 0 < m) : t * v E - v E / m ≤ v (t • E) := by
  have hm' : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have ha : 0 ≤ v E := hv.nonneg E hE
  have hk_le : ((⌊t * m⌋₊ : ℕ) : ℝ) ≤ t * m := Nat.floor_le (by positivity)
  have hk_gt : t * m < ((⌊t * m⌋₊ : ℕ) : ℝ) + 1 := Nat.lt_floor_add_one _
  generalize ⌊t * m⌋₊ = k at hk_le hk_gt
  have hkm : k ≤ m := by
    have : (k : ℝ) ≤ m := hk_le.trans (by nlinarith)
    exact_mod_cast this
  have hq : (k : ℝ) / m ≤ t := by rw [div_le_iff₀ hm']; exact hk_le
  have hmono : v (((k : ℝ) / m) • E) ≤ v (t • E) := by
    refine hv.mono (hE.smul ht ht1) (posSemidef_real_smul hE.1 (by positivity)) ?_
    have e : t • E - ((k : ℝ) / m) • E = (t - (k : ℝ) / m) • E := by module
    rw [e]
    exact posSemidef_real_smul hE.1 (by linarith)
  rw [hv.rat_smul hE hm hkm] at hmono
  have h3 : t - 1 / m ≤ (k : ℝ) / m := by
    rw [le_div_iff₀ hm', sub_mul, one_div, inv_mul_cancel₀ hm'.ne']
    linarith
  calc t * v E - v E / m = (t - 1 / m) * v E := by ring
    _ ≤ (k : ℝ) / m * v E := mul_le_mul_of_nonneg_right h3 ha
    _ ≤ v (t • E) := hmono

/-- **Homogeneity.** `v (t • E) = t * v E` for every real `t` in [0, 1]. -/
lemma real_smul {E : Matrix ι ι ℂ} (hE : IsEffect E) {t : ℝ} (ht : 0 ≤ t) (ht1 : t ≤ 1) :
    v (t • E) = t * v E := by
  have ha : 0 ≤ v E := hv.nonneg E hE
  have hsum : v (t • E) + v ((1 - t) • E) = v E := by
    have e : t • E + (1 - t) • E = E := by module
    have h := hv.add (t • E) ((1 - t) • E) (hE.smul ht ht1)
      (hE.smul (by linarith) (by linarith)) (by rw [e]; exact hE)
    rw [e] at h
    exact h.symm
  have key : ∀ ε : ℝ, 0 < ε → t * v E - ε ≤ v (t • E) ∧ v (t • E) ≤ t * v E + ε := by
    intro ε hε
    obtain ⟨m, hm⟩ := exists_nat_gt (v E / ε)
    have hm0 : (0 : ℝ) < m := lt_of_le_of_lt (div_nonneg ha hε.le) hm
    have hmpos : 0 < m := by exact_mod_cast hm0
    have hsmall : v E / m < ε := by
      rw [div_lt_iff₀ hm0]
      rw [div_lt_iff₀ hε] at hm
      linarith
    have l1 := hv.real_smul_lower hE ht ht1 hmpos
    have l2 := hv.real_smul_lower hE (t := 1 - t) (by linarith) (by linarith) hmpos
    constructor <;> nlinarith
  refine le_antisymm ?_ ?_
  · exact le_of_forall_pos_le_add fun ε hε => (key ε hε).2
  · refine le_of_forall_pos_le_add fun ε hε => ?_
    have := (key ε hε).1
    linarith

end IsAssignment

/-! ## Every Hermitian matrix is bounded -/

/-- `c` bounds `A`: `c > 0` and `-c ≤ A ≤ c`. -/
def IsBound (A : Matrix ι ι ℂ) (c : ℝ) : Prop :=
  0 < c ∧ (c • (1 : Matrix ι ι ℂ) - A).PosSemidef ∧ (c • (1 : Matrix ι ι ℂ) + A).PosSemidef

/-- The sum of two bounds bounds the sum. -/
lemma IsBound.add {A B : Matrix ι ι ℂ} {c d : ℝ} (hc : IsBound A c) (hd : IsBound B d) :
    IsBound (A + B) (c + d) := by
  refine ⟨add_pos hc.1 hd.1, ?_, ?_⟩
  · have e : (c + d) • (1 : Matrix ι ι ℂ) - (A + B)
        = (c • (1 : Matrix ι ι ℂ) - A) + (d • (1 : Matrix ι ι ℂ) - B) := by module
    rw [e]; exact hc.2.1.add hd.2.1
  · have e : (c + d) • (1 : Matrix ι ι ℂ) + (A + B)
        = (c • (1 : Matrix ι ι ℂ) + A) + (d • (1 : Matrix ι ι ℂ) + B) := by module
    rw [e]; exact hc.2.2.add hd.2.2

/-- A positive multiple of a bound bounds the multiple. -/
lemma IsBound.smul {A : Matrix ι ι ℂ} {c : ℝ} (hc : IsBound A c) {t : ℝ} (ht : 0 < t) :
    IsBound (t • A) (t * c) := by
  refine ⟨mul_pos ht hc.1, ?_, ?_⟩
  · have e : (t * c) • (1 : Matrix ι ι ℂ) - t • A = t • (c • (1 : Matrix ι ι ℂ) - A) := by module
    rw [e]; exact posSemidef_real_smul hc.2.1 ht.le
  · have e : (t * c) • (1 : Matrix ι ι ℂ) + t • A = t • (c • (1 : Matrix ι ι ℂ) + A) := by module
    rw [e]; exact posSemidef_real_smul hc.2.2 ht.le

/-- An effect is bounded by 1. -/
lemma IsEffect.isBound_one {E : Matrix ι ι ℂ} (hE : IsEffect E) : IsBound E 1 := by
  refine ⟨one_pos, ?_, ?_⟩
  · have e : (1 : ℝ) • (1 : Matrix ι ι ℂ) - E = 1 - E := by module
    rw [e]; exact hE.2
  · have e : (1 : ℝ) • (1 : Matrix ι ι ℂ) + E = 1 + E := by module
    rw [e]; exact PosSemidef.one.add hE.1

/-! ## The extension to Hermitian matrices -/

/-- The effect `(A + c) / (2c)` attached to a matrix `A` bounded by `c`. -/
noncomputable def shift (A : Matrix ι ι ℂ) (c : ℝ) : Matrix ι ι ℂ :=
  (2 * c)⁻¹ • (A + c • (1 : Matrix ι ι ℂ))

lemma isEffect_shift {A : Matrix ι ι ℂ} {c : ℝ} (h : IsBound A c) : IsEffect (shift A c) := by
  obtain ⟨hc, h1, h2⟩ := h
  refine ⟨?_, ?_⟩
  · unfold shift
    rw [add_comm]
    exact posSemidef_real_smul h2 (by positivity)
  · have e : 1 - shift A c = (2 * c)⁻¹ • (c • (1 : Matrix ι ι ℂ) - A) := by
      unfold shift
      match_scalars <;> field_simp
      ring
    rw [e]
    exact posSemidef_real_smul h1 (by positivity)

/-- The candidate value of the extension at `A`, computed with the bound `c`. -/
noncomputable def W (v : Matrix ι ι ℂ → ℝ) (A : Matrix ι ι ℂ) (c : ℝ) : ℝ :=
  2 * c * v (shift A c) - c

namespace IsAssignment

variable {v : Matrix ι ι ℂ → ℝ} (hv : IsAssignment v)
include hv

lemma W_indep_of_le {A : Matrix ι ι ℂ} {c d : ℝ} (hc : IsBound A c) (hd : IsBound A d)
    (hcd : c ≤ d) : W v A c = W v A d := by
  have hc0 : 0 < c := hc.1
  have hd0 : 0 < d := hd.1
  have e : shift A d = (c / d) • shift A c + ((d - c) / (2 * d)) • (1 : Matrix ι ι ℂ) := by
    unfold shift
    match_scalars <;> field_simp
    ring
  have h1 : IsEffect ((c / d) • shift A c) :=
    (isEffect_shift hc).smul (by positivity) (by rw [div_le_one hd0]; exact hcd)
  have h2 : IsEffect (((d - c) / (2 * d)) • (1 : Matrix ι ι ℂ)) :=
    isEffect_one.smul (div_nonneg (by linarith) (by positivity))
      (by rw [div_le_one (by positivity)]; linarith)
  have h3 := hv.add _ _ h1 h2 (by rw [← e]; exact isEffect_shift hd)
  rw [← e, hv.real_smul (isEffect_shift hc) (by positivity) (by rw [div_le_one hd0]; exact hcd),
    hv.real_smul isEffect_one (div_nonneg (by linarith) (by positivity))
      (by rw [div_le_one (by positivity)]; linarith), hv.one] at h3
  unfold W
  rw [h3]
  field_simp
  ring

/-- The value `W v A c` does not depend on the bound `c`. -/
lemma W_indep {A : Matrix ι ι ℂ} {c d : ℝ} (hc : IsBound A c) (hd : IsBound A d) :
    W v A c = W v A d := by
  rcases le_total c d with h | h
  · exact hv.W_indep_of_le hc hd h
  · exact (hv.W_indep_of_le hd hc h).symm

end IsAssignment

section Extension

variable [Finite ι]

/-- Every Hermitian matrix has a bound, by the spectral theorem. -/
lemma exists_isBound {A : Matrix ι ι ℂ} (hA : A.IsHermitian) : ∃ c, IsBound A c := by
  cases nonempty_fintype ι
  have hspec := hA.spectral_theorem
  rw [Unitary.conjStarAlgAut_apply] at hspec
  set U : Matrix ι ι ℂ := (hA.eigenvectorUnitary : Matrix ι ι ℂ) with hU
  have hUU : U * star U = 1 := Unitary.coe_mul_star_self _
  have habs : ∀ i, |hA.eigenvalues i| ≤ ∑ j, |hA.eigenvalues j| := fun i =>
    Finset.single_le_sum (f := fun j => |hA.eigenvalues j|) (fun j _ => abs_nonneg _)
      (Finset.mem_univ i)
  set c : ℝ := 1 + ∑ j, |hA.eigenvalues j| with hc
  have hcpos : 0 < c := by
    have : 0 ≤ ∑ j, |hA.eigenvalues j| := Finset.sum_nonneg fun j _ => abs_nonneg _
    linarith
  have hone : c • (1 : Matrix ι ι ℂ) = U * diagonal (fun _ => (c : ℂ)) * star U := by
    have h1 : diagonal (fun _ : ι => (c : ℂ)) = (c : ℂ) • (1 : Matrix ι ι ℂ) := by
      ext i j; by_cases h : i = j <;> simp [h]
    rw [h1, mul_smul_comm, smul_mul_assoc, mul_one, hUU]
    ext i j; simp
  refine ⟨c, hcpos, ?_, ?_⟩
  · have e : c • (1 : Matrix ι ι ℂ) - A
        = U * diagonal (fun i => ((c - hA.eigenvalues i : ℝ) : ℂ)) * Uᴴ := by
      rw [hone]
      conv_lhs => rw [hspec]
      rw [← sub_mul, ← mul_sub, diagonal_sub, star_eq_conjTranspose]
      congr 3
      ext i; simp
    rw [e]
    refine PosSemidef.mul_mul_conjTranspose_same (posSemidef_diagonal_iff.mpr fun i => ?_) U
    have := habs i
    have := le_abs_self (hA.eigenvalues i)
    exact_mod_cast (by linarith : (0 : ℝ) ≤ c - hA.eigenvalues i)
  · have e : c • (1 : Matrix ι ι ℂ) + A
        = U * diagonal (fun i => ((c + hA.eigenvalues i : ℝ) : ℂ)) * Uᴴ := by
      rw [hone]
      conv_lhs => rw [hspec]
      rw [← add_mul, ← mul_add, diagonal_add, star_eq_conjTranspose]
      congr 3
      ext i; simp
    rw [e]
    refine PosSemidef.mul_mul_conjTranspose_same (posSemidef_diagonal_iff.mpr fun i => ?_) U
    have := habs i
    have := neg_abs_le (hA.eigenvalues i)
    exact_mod_cast (by linarith : (0 : ℝ) ≤ c + hA.eigenvalues i)

open Classical in
/-- The extension of an assignment to all matrices: on a Hermitian `A` it is `W v A c` for any bound
`c` of `A`; elsewhere it is 0 (never used). -/
noncomputable def ext (v : Matrix ι ι ℂ → ℝ) (A : Matrix ι ι ℂ) : ℝ :=
  if h : A.IsHermitian then W v A (Classical.choose (exists_isBound h)) else 0

namespace IsAssignment

variable {v : Matrix ι ι ℂ → ℝ} (hv : IsAssignment v)
include hv

lemma ext_eq {A : Matrix ι ι ℂ} (hA : A.IsHermitian) {c : ℝ} (hc : IsBound A c) :
    ext v A = W v A c := by
  unfold ext
  rw [dif_pos hA]
  exact hv.W_indep (Classical.choose_spec (exists_isBound hA)) hc

/-- The extension is additive on Hermitian matrices. -/
lemma ext_add {A B : Matrix ι ι ℂ} (hA : A.IsHermitian) (hB : B.IsHermitian) :
    ext v (A + B) = ext v A + ext v B := by
  obtain ⟨c, hc⟩ := exists_isBound hA
  obtain ⟨d, hd⟩ := exists_isBound hB
  have hc0 : 0 < c := hc.1
  have hd0 : 0 < d := hd.1
  have e : shift (A + B) (c + d) = (c / (c + d)) • shift A c + (d / (c + d)) • shift B d := by
    unfold shift
    match_scalars <;> field_simp
  have hcr : c / (c + d) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
  have hdr : d / (c + d) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
  have h1 : IsEffect ((c / (c + d)) • shift A c) :=
    (isEffect_shift hc).smul (by positivity) hcr
  have h2 : IsEffect ((d / (c + d)) • shift B d) :=
    (isEffect_shift hd).smul (by positivity) hdr
  have h3 := hv.add _ _ h1 h2 (by rw [← e]; exact isEffect_shift (hc.add hd))
  rw [← e, hv.real_smul (isEffect_shift hc) (by positivity) hcr,
    hv.real_smul (isEffect_shift hd) (by positivity) hdr] at h3
  rw [hv.ext_eq (hA.add hB) (hc.add hd), hv.ext_eq hA hc, hv.ext_eq hB hd]
  unfold W
  rw [h3]
  field_simp
  ring

lemma ext_zero : ext v 0 = 0 := by
  have h := hv.ext_add (A := 0) (B := 0) isHermitian_zero isHermitian_zero
  rw [add_zero] at h
  linarith

lemma ext_neg {A : Matrix ι ι ℂ} (hA : A.IsHermitian) : ext v (-A) = -ext v A := by
  have h := hv.ext_add hA hA.neg
  rw [add_neg_cancel, hv.ext_zero] at h
  linarith

lemma ext_smul_pos {A : Matrix ι ι ℂ} (hA : A.IsHermitian) {t : ℝ} (ht : 0 < t) :
    ext v (t • A) = t * ext v A := by
  obtain ⟨c, hc⟩ := exists_isBound hA
  have hc0 : 0 < c := hc.1
  have htA : (t • A).IsHermitian := isHermitian_real_smul hA t
  have e : shift (t • A) (t * c) = shift A c := by
    unfold shift
    match_scalars <;> field_simp
  rw [hv.ext_eq htA (hc.smul ht), hv.ext_eq hA hc]
  unfold W
  rw [e]
  ring

/-- The extension is homogeneous over the reals on Hermitian matrices. -/
lemma ext_smul {A : Matrix ι ι ℂ} (hA : A.IsHermitian) (t : ℝ) :
    ext v (t • A) = t * ext v A := by
  rcases lt_trichotomy t 0 with ht | ht | ht
  · have e : t • A = -((-t) • A) := by module
    rw [e, hv.ext_neg (isHermitian_real_smul hA (-t)), hv.ext_smul_pos hA (neg_pos.mpr ht)]
    ring
  · subst ht
    have e : (0 : ℝ) • A = 0 := by module
    rw [e, hv.ext_zero]
    ring
  · exact hv.ext_smul_pos hA ht

/-- On effects the extension is the assignment itself. -/
lemma ext_effect {E : Matrix ι ι ℂ} (hE : IsEffect E) : ext v E = v E := by
  have e : shift E 1 = (1 / 2 : ℝ) • E + (1 / 2 : ℝ) • (1 : Matrix ι ι ℂ) := by
    unfold shift
    match_scalars <;> norm_num
  have h1 : IsEffect ((1 / 2 : ℝ) • E) := hE.smul (by norm_num) (by norm_num)
  have h2 : IsEffect ((1 / 2 : ℝ) • (1 : Matrix ι ι ℂ)) :=
    isEffect_one.smul (by norm_num) (by norm_num)
  have h3 := hv.add _ _ h1 h2 (by rw [← e]; exact isEffect_shift hE.isBound_one)
  rw [← e, hv.real_smul hE (by norm_num) (by norm_num),
    hv.real_smul isEffect_one (by norm_num) (by norm_num), hv.one] at h3
  rw [hv.ext_eq hE.1.isHermitian hE.isBound_one]
  unfold W
  rw [h3]
  ring

/-- The extension is non-negative on positive semidefinite matrices. -/
lemma ext_nonneg {A : Matrix ι ι ℂ} (hA : A.PosSemidef) : 0 ≤ ext v A := by
  obtain ⟨c, hc⟩ := exists_isBound hA.isHermitian
  have hc0 : 0 < c := hc.1
  have hF : IsEffect (c⁻¹ • A) := by
    refine ⟨posSemidef_real_smul hA (by positivity), ?_⟩
    have e : 1 - c⁻¹ • A = c⁻¹ • (c • (1 : Matrix ι ι ℂ) - A) := by
      match_scalars <;> field_simp
    rw [e]
    exact posSemidef_real_smul hc.2.1 (by positivity)
  have e : A = c • (c⁻¹ • A) := by match_scalars; field_simp
  rw [e, hv.ext_smul hF.1.isHermitian, hv.ext_effect hF]
  exact mul_nonneg hc0.le (hv.nonneg _ hF)

end IsAssignment

end Extension

/-! ## From the extension to a density matrix -/

variable [Fintype ι]

namespace IsAssignment

variable {v : Matrix ι ι ℂ → ℝ} (hv : IsAssignment v)

/-- The real-linear functional `X ↦ ext v ((X + Xᴴ) / 2)` on all matrices. -/
noncomputable def realFunctional : Matrix ι ι ℂ →ₗ[ℝ] ℝ where
  toFun X := ext v (herm X)
  map_add' X Y := by
    rw [herm_add, hv.ext_add (herm_isHermitian X) (herm_isHermitian Y)]
  map_smul' t X :=
    (congrArg (ext v) (herm_real_smul t X)).trans (hv.ext_smul (herm_isHermitian X) t)

/-- The complex-linear functional extending the assignment. -/
noncomputable def functional : Matrix ι ι ℂ →ₗ[ℂ] ℂ :=
  @Module.Dual.extendRCLike ℂ _ (Matrix ι ι ℂ) _ _ _
    (IsScalarTower.mk fun r c X => by
      ext i j
      simp only [smul_apply, smul_eq_mul]
      exact smul_mul_assoc r c (X i j))
    hv.realFunctional

lemma functional_apply (X : Matrix ι ι ℂ) :
    hv.functional X = (ext v (herm X) : ℂ) - Complex.I * (ext v (herm (Complex.I • X)) : ℂ) :=
  rfl

/-- On Hermitian matrices the functional is the (real) extension. -/
lemma functional_of_isHermitian {H : Matrix ι ι ℂ} (hH : H.IsHermitian) :
    hv.functional H = (ext v H : ℂ) := by
  rw [hv.functional_apply, herm_of_isHermitian hH, herm_I_smul_of_isHermitian hH, hv.ext_zero]
  simp

/-- The functional commutes with the adjoint: it is a Hermitian functional. -/
lemma functional_conjTranspose (X : Matrix ι ι ℂ) :
    hv.functional Xᴴ = star (hv.functional X) := by
  rw [hv.functional_apply, hv.functional_apply, herm_conjTranspose, herm_I_smul_conjTranspose,
    hv.ext_neg (herm_isHermitian _)]
  simp only [Complex.ofReal_neg, mul_neg, sub_neg_eq_add, star_sub, star_mul', Complex.star_def,
    Complex.conj_ofReal, Complex.conj_I, neg_mul]

/-- The density matrix of the assignment: `ρ i j = functional (single j i 1)`. -/
noncomputable def density : Matrix ι ι ℂ :=
  of fun i j => hv.functional (single j i 1)

/-- The functional is the trace against the density matrix: `tr (ρ * X) = functional X`.
This is the instance, for this functional, of the general fact that every linear functional on
matrices is a trace against a matrix. -/
lemma trace_density_mul (X : Matrix ι ι ℂ) : (hv.density * X).trace = hv.functional X := by
  have hX : hv.functional X = ∑ i, ∑ j, X i j * hv.functional (single i j 1) := by
    conv_lhs => rw [matrix_eq_sum_single X]
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    have h : single i j (X i j) = X i j • single i j (1 : ℂ) := by
      rw [smul_single, smul_eq_mul, mul_one]
    rw [h, map_smul, smul_eq_mul]
  rw [hX, trace]
  simp only [diag_apply, mul_apply, density, of_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring

lemma density_isHermitian : hv.density.IsHermitian := by
  ext i j
  rw [conjTranspose_apply]
  simp only [density, of_apply]
  rw [← hv.functional_conjTranspose]
  congr 1
  ext a b
  simp only [conjTranspose_apply, single_apply]
  by_cases h : i = b ∧ j = a
  · rw [if_pos h, if_pos ⟨h.2, h.1⟩]; simp
  · rw [if_neg h, if_neg (fun h' => h ⟨h'.2, h'.1⟩)]; simp

lemma density_posSemidef : hv.density.PosSemidef := by
  refine PosSemidef.of_dotProduct_mulVec_nonneg hv.density_isHermitian fun x => ?_
  have h1 : star x ⬝ᵥ (hv.density *ᵥ x) = (hv.density * vecMulVec x (star x)).trace := by
    rw [mul_vecMulVec, trace_vecMulVec, dotProduct_comm]
  have hP : (vecMulVec x (star x)).PosSemidef := posSemidef_vecMulVec_self_star x
  rw [h1, hv.trace_density_mul, hv.functional_of_isHermitian hP.isHermitian]
  exact_mod_cast hv.ext_nonneg hP

lemma density_trace : hv.density.trace = 1 := by
  have h := hv.trace_density_mul 1
  rw [mul_one, hv.functional_of_isHermitian isHermitian_one, hv.ext_effect isEffect_one,
    hv.one] at h
  exact_mod_cast h

lemma density_apply {E : Matrix ι ι ℂ} (hE : IsEffect E) :
    (v E : ℂ) = (hv.density * E).trace := by
  rw [hv.trace_density_mul, hv.functional_of_isHermitian hE.1.isHermitian, hv.ext_effect hE]

end IsAssignment

/-! ## Busch's theorem -/

/-- **Busch's theorem in finite dimension.** If `v` assigns a non-negative real to every effect,
with `v 1 = 1` and `v (E + F) = v E + v F` whenever `E`, `F` and `E + F` are effects, then there
is a positive semidefinite `ρ` of trace 1 with `v E = tr (ρ * E)` for every effect `E`. -/
theorem busch_effects_trace (v : Matrix ι ι ℂ → ℝ)
    (h_nonneg : ∀ E, IsEffect E → 0 ≤ v E)
    (h_one : v 1 = 1)
    (h_add : ∀ E F, IsEffect E → IsEffect F → IsEffect (E + F) → v (E + F) = v E + v F) :
    ∃ ρ : Matrix ι ι ℂ, ρ.PosSemidef ∧ ρ.trace = 1 ∧
      ∀ E, IsEffect E → (v E : ℂ) = (ρ * E).trace := by
  have hv : IsAssignment v := ⟨h_nonneg, h_one, h_add⟩
  exact ⟨hv.density, hv.density_posSemidef, hv.density_trace, fun E hE => hv.density_apply hE⟩

/-- The same theorem in the form stated for `n × n` complex matrices, with the assignment taking
values in [0, 1]. (The upper bound is not needed: it follows from the other premises.) -/
theorem busch_effects_trace_fin (n : ℕ) (v : Matrix (Fin n) (Fin n) ℂ → ℝ)
    (h_range : ∀ E, IsEffect E → v E ∈ Set.Icc (0 : ℝ) 1)
    (h_one : v 1 = 1)
    (h_add : ∀ E F, IsEffect E → IsEffect F → IsEffect (E + F) → v (E + F) = v E + v F) :
    ∃ ρ : Matrix (Fin n) (Fin n) ℂ, ρ.PosSemidef ∧ ρ.trace = 1 ∧
      ∀ E, IsEffect E → (v E : ℂ) = (ρ * E).trace :=
  busch_effects_trace v (fun E hE => (h_range E hE).1) h_one h_add

/-- The density matrix is unique: two matrices with the same trace pairing against every effect
are equal. -/
theorem density_unique {ρ σ : Matrix ι ι ℂ}
    (h : ∀ E, IsEffect E → (ρ * E).trace = (σ * E).trace) : ρ = σ := by
  have hE : ∀ E, IsEffect E → ((ρ - σ) * E).trace = 0 := fun E hE => by
    rw [sub_mul, trace_sub, h E hE, sub_self]
  have h1 : (ρ - σ).trace = 0 := by simpa using hE 1 isEffect_one
  have hH : ∀ A : Matrix ι ι ℂ, A.IsHermitian → ((ρ - σ) * A).trace = 0 := by
    intro A hA
    obtain ⟨c, hc⟩ := exists_isBound hA
    have hc0 : 0 < c := hc.1
    have hs := hE _ (isEffect_shift hc)
    have e : A = (2 * c) • shift A c - c • (1 : Matrix ι ι ℂ) := by
      unfold shift
      match_scalars <;> field_simp
      ring
    rw [e, real_smul_eq, real_smul_eq c, mul_sub, mul_smul_comm, mul_smul_comm, trace_sub,
      trace_smul, trace_smul, hs, mul_one, h1]
    simp
  have hall : ∀ X : Matrix ι ι ℂ, ((ρ - σ) * X).trace = 0 := by
    intro X
    have e : X = herm X - Complex.I • herm (Complex.I • X) := by
      unfold herm
      ext i j
      simp only [sub_apply, smul_apply, add_apply, conjTranspose_apply, Complex.real_smul,
        smul_eq_mul, star_mul', Complex.star_def, Complex.conj_I]
      push_cast
      linear_combination ((1 / 2 : ℂ) * (X i j - (starRingEnd ℂ) (X j i))) * Complex.I_sq
    rw [e, mul_sub, trace_sub, mul_smul_comm, trace_smul, hH _ (herm_isHermitian _),
      hH _ (herm_isHermitian _)]
    simp
  have h0 := hall (ρ - σ)ᴴ
  rw [trace_mul_conjTranspose_self_eq_zero_iff] at h0
  exact sub_eq_zero.mp h0

/-- **Busch's theorem with uniqueness.** The density matrix of an additive assignment on effects
exists and is unique. -/
theorem busch_effects_trace_unique (v : Matrix ι ι ℂ → ℝ)
    (h_nonneg : ∀ E, IsEffect E → 0 ≤ v E)
    (h_one : v 1 = 1)
    (h_add : ∀ E F, IsEffect E → IsEffect F → IsEffect (E + F) → v (E + F) = v E + v F) :
    ∃! ρ : Matrix ι ι ℂ, ρ.PosSemidef ∧ ρ.trace = 1 ∧
      ∀ E, IsEffect E → (v E : ℂ) = (ρ * E).trace := by
  obtain ⟨ρ, hρ⟩ := busch_effects_trace v h_nonneg h_one h_add
  refine ⟨ρ, hρ, fun σ hσ => density_unique fun E hE => ?_⟩
  rw [← hσ.2.2 E hE, ← hρ.2.2 E hE]

end ChainTheory.Busch
