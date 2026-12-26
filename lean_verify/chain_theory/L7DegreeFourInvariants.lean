import Mathlib
import L7DegreeThreeInvariants

/-!
# The invariant multilinear forms of Mₙ: the k! trace monomials for k ≤ n (L7, order four)

`R8KnownGivesPairing`, `L7L21InvariantPairing` and `L7DegreeThreeInvariants` classify what every
matching fixes at orders one, two and three. Here the matrix-unit method of the order-three file
is carried out uniformly in the order k, for k ≤ n, and then specialised to order four.

**The trace monomials.** For a permutation σ of the k slots, `traceMonomial σ` is the k-linear form

  (X₀, …, X_{k-1}) ↦ Σ over index families i of Π_m (X_m)_{i_m, i_{σ m}}.

The column index of slot m is contracted with the row index of slot σ m.

**Main theorems.**
* `invariant_multilinear_classification`. For k ≤ n, in characteristic zero, a k-linear form T on
  Mₙ(K) that is invariant under every matching, in the infinitesimal form
  Σ_m T(X₀, …, [A, X_m], …, X_{k-1}) = 0 for all A, is a linear combination of the k! trace
  monomials.
* `traceMonomial_independent`. For k ≤ n (any field) the k! trace monomials are linearly
  independent, so the coefficients are unique.
* `invariant_quadrilinear_classification` (order four). For n ≥ 4, in characteristic zero, a
  4-linear form T, given in curried form, with
  T([A,W],X,Y,Z) + T(W,[A,X],Y,Z) + T(W,X,[A,Y],Z) + T(W,X,Y,[A,Z]) = 0 for all A, W, X, Y, Z, is a
  linear combination of the 24 trace monomials `traceMonomial σ ![W, X, Y, Z]`.
  `quadrilinear_trace_monomials_independent` gives independence in the same form.
* The 24 lemmas `traceMonomial₄_…` identify the trace monomial of every one of the 24
  permutations of four slots with a product of traces of words: six of the shape tr(WXYZ), eight
  of the shape tr(WXY)·tr(Z), three of the shape tr(WX)·tr(YZ), six of the shape
  tr(WX)·tr(Y)·tr(Z), and tr(W)·tr(X)·tr(Y)·tr(Z). With them,
  `invariant_quadrilinear_classification_explicit` and
  `quadrilinear_trace_monomials_independent_explicit` restate the order-four results with the 24
  terms written out and no reference to permutations.
* `trace_monomials_dependent_three`. On 3 × 3 matrices the 24 products of traces satisfy a linear
  relation with all coefficients ±1 (the signed sum over the 24 permutations). So the bound n ≥ 4
  cannot be lowered in the independence statement.
* `invariant_trilinear_classification_of_general`. A check: the general theorem at k = 3, with
  the six trace monomials written out by the lemmas `traceMonomial₃_…`, gives the statement of
  `ChainTheory.Trilinear.invariant_trilinear_classification` again.

**Method.** The proof works on matrix units, as in the order-three file.
1. Invariance under A = E_pq gives one linear relation among the values u(r, c) of T on the
   families of matrix units E_{r_m c_m} (`unit_relation`).
2. Diagonal matchings (p = q) give the weight condition: in characteristic zero u(r, c) vanishes
   unless every index occurs equally often among the rows r and the columns c (`weight_zero`).
3. Fix k distinct indices a (this needs k ≤ n). An invariant form that vanishes on the k! reference
   families, with columns a and rows a ∘ π, vanishes identically (`eq_zero_of_reference`): the
   weight condition kills every other row pattern over the columns a, and an induction on the
   slots moves the columns away from a one slot at a time, using the relation of step 1.
4. Every trace monomial is invariant (`traceMonomial_isInvariant`), and on the reference families
   the k! monomials take the values of a permutation matrix (`traceMonomial_reference`).
   Subtracting the right combination from T leaves a form that step 3 kills.

**Not proved here.**
* The case n < k. In particular the classification at order four for n ≤ 3 (that the 24 monomials
  still span) is not proved; only the failure of independence at n = 3 is.
* For general k the trace monomial is not identified with a product of traces of words along the
  cycles of σ. That identification is proved only for k = 3 and k = 4, one permutation at a time.
* Invariance is taken in the infinitesimal form above, as a hypothesis. Nothing is proved here
  about invariance under conjugation by invertible matrices.
* The classification is stated in characteristic zero, which this proof uses in the weight
  condition. Other characteristics are not treated, and whether the hypothesis is needed is not
  examined here.

Genuine Mathlib proofs; no `sorry`, no `native_decide`, no new axioms. `decide` is used only for
index facts about explicit permutations of three or four letters: their values, and the fact that
the listed 24 (or 6) permutations are distinct.
-/

open Matrix

namespace ChainTheory.Multilinear

variable {K : Type*} [Field K] [CharZero K] {n k : ℕ}

local notation "M" => Matrix (Fin n) (Fin n) K

/-! ## Matrix units and invariance -/

/-- The family of matrix units E_{r₀c₀}, …, E_{r_{k-1}c_{k-1}} with row indices `r` and column
indices `c`. -/
def unitFam (r c : Fin k → Fin n) : Fin k → M := fun m => single (r m) (c m) (1 : K)

/-- The value u(r, c) of a multilinear form on the family of matrix units with rows `r` and
columns `c`. -/
def unitVal (T : MultilinearMap K (fun _ : Fin k => M) K) (r c : Fin k → Fin n) : K :=
  T (unitFam r c)

/-- Invariance under every matching, in infinitesimal form: the sum over the slots m of
T(X₀, …, [A, X_m], …, X_{k-1}) vanishes. -/
def IsInvariant (T : MultilinearMap K (fun _ : Fin k => M) K) : Prop :=
  ∀ (A : M) (X : Fin k → M), ∑ m, T (Function.update X m (A * X m - X m * A)) = 0

omit [CharZero K] in
/-- Replacing slot `m` of a family of matrix units by E_{p, c_m} changes the row index of slot
`m` to `p`. -/
lemma unitFam_update_row (r c : Fin k → Fin n) (m : Fin k) (p : Fin n) :
    Function.update (unitFam r c) m (single p (c m) (1 : K))
      = unitFam (K := K) (Function.update r m p) c := by
  funext s
  by_cases h : s = m
  · subst h; simp [unitFam]
  · simp [unitFam, Function.update_of_ne h]

omit [CharZero K] in
/-- Replacing slot `m` of a family of matrix units by E_{r_m, q} changes the column index of slot
`m` to `q`. -/
lemma unitFam_update_col (r c : Fin k → Fin n) (m : Fin k) (q : Fin n) :
    Function.update (unitFam r c) m (single (r m) q (1 : K))
      = unitFam (K := K) r (Function.update c m q) := by
  funext s
  by_cases h : s = m
  · subst h; simp [unitFam]
  · simp [unitFam, Function.update_of_ne h]

omit [CharZero K] in
/-- A multilinear form that vanishes on all families of matrix units is zero. -/
lemma eq_zero_of_unitVal {T : MultilinearMap K (fun _ : Fin k => M) K}
    (h : ∀ r c, unitVal T r c = 0) : T = 0 := by
  refine Module.Basis.ext_multilinear (fun _ => Matrix.stdBasis K (Fin n) (Fin n)) fun v => ?_
  have e : (fun i : Fin k => Matrix.stdBasis K (Fin n) (Fin n) (v i))
      = unitFam (fun i => (v i).1) (fun i => (v i).2) := by
    funext i
    exact Matrix.stdBasis_eq_single K (v i).1 (v i).2
  rw [e]
  exact h _ _

omit [CharZero K] in
/-- The invariance relation on matrix units, from the matching A = E_pq: the sum over the slots m
of [q = r_m]·u(r[m ↦ p], c) − [c_m = p]·u(r, c[m ↦ q]) vanishes. -/
lemma unit_relation {T : MultilinearMap K (fun _ : Fin k => M) K} (hT : IsInvariant T)
    (p q : Fin n) (r c : Fin k → Fin n) :
    ∑ m, ((if q = r m then unitVal T (Function.update r m p) c else (0 : K))
      - (if c m = p then unitVal T r (Function.update c m q) else 0)) = 0 := by
  refine Eq.trans (Finset.sum_congr rfl fun m _ => ?_) (hT (single p q 1) (unitFam r c))
  have e : single p q (1 : K) * unitFam r c m - unitFam r c m * single p q 1
      = (if q = r m then (1 : K) else 0) • single p (c m) (1 : K)
        - (if c m = p then (1 : K) else 0) • single (r m) q (1 : K) :=
    Trilinear.comm_unit p q (r m) (c m)
  rw [e, MultilinearMap.map_update_sub, MultilinearMap.map_update_smul,
    MultilinearMap.map_update_smul, unitFam_update_row, unitFam_update_col]
  simp only [unitVal, smul_eq_mul, ite_mul, one_mul, zero_mul]

omit [CharZero K] in
/-- Diagonal matchings: (number of row indices equal to p − number of column indices equal to p)
times u(r, c) vanishes. -/
lemma diag_relation {T : MultilinearMap K (fun _ : Fin k => M) K} (hT : IsInvariant T)
    (p : Fin n) (r c : Fin k → Fin n) :
    (((Finset.univ.filter fun m => r m = p).card : K)
      - ((Finset.univ.filter fun m => c m = p).card : K)) * unitVal T r c = 0 := by
  have h := unit_relation hT p p r c
  have e : ∀ m : Fin k, ((if p = r m then unitVal T (Function.update r m p) c else (0 : K))
      - (if c m = p then unitVal T r (Function.update c m p) else 0))
      = ((if r m = p then (1 : K) else 0) - (if c m = p then (1 : K) else 0))
        * unitVal T r c := by
    intro m
    by_cases h1 : r m = p <;> by_cases h2 : c m = p
    · rw [if_pos h1.symm, if_pos h2, if_pos h1, if_pos h2, ← h1,
        Function.update_eq_self, h1, ← h2, Function.update_eq_self]
      ring
    · rw [if_pos h1.symm, if_neg h2, if_pos h1, if_neg h2, ← h1, Function.update_eq_self]
      ring
    · rw [if_neg (Ne.symm h1), if_pos h2, if_neg h1, if_pos h2, ← h2, Function.update_eq_self]
      ring
    · rw [if_neg (Ne.symm h1), if_neg h2, if_neg h1, if_neg h2]
      ring
  rw [Finset.sum_congr rfl fun m _ => e m, ← Finset.sum_mul, Finset.sum_sub_distrib,
    Finset.sum_boole, Finset.sum_boole] at h
  exact h

/-- The weight condition (characteristic zero): for an invariant form, u(r, c) vanishes unless
every index p occurs equally often among the rows and among the columns. -/
lemma weight_zero {T : MultilinearMap K (fun _ : Fin k => M) K} (hT : IsInvariant T)
    (p : Fin n) (r c : Fin k → Fin n)
    (hp : (Finset.univ.filter fun m => r m = p).card
      ≠ (Finset.univ.filter fun m => c m = p).card) :
    unitVal T r c = 0 := by
  refine (mul_eq_zero.mp (diag_relation hT p r c)).resolve_left ?_
  exact fun h => hp (Nat.cast_injective (sub_eq_zero.mp h))

/-- Over injective columns `a`, a non-zero value u(r, a) of an invariant form forces the rows to
be a rearrangement of the columns: r = a ∘ π for a permutation π (characteristic zero). -/
lemma exists_perm_of_unitVal_ne_zero {T : MultilinearMap K (fun _ : Fin k => M) K}
    (hT : IsInvariant T) {a : Fin k → Fin n} (ha : Function.Injective a) (r : Fin k → Fin n)
    (hu : unitVal T r a ≠ 0) : ∃ π : Equiv.Perm (Fin k), r = a ∘ π := by
  have hcount : ∀ p, (Finset.univ.filter fun m => r m = p).card
      = (Finset.univ.filter fun m => a m = p).card := by
    intro p
    by_contra hne
    exact hu (weight_zero hT p r a hne)
  have hex : ∀ m, ∃ j, a j = r m := by
    intro m
    have hpos : 0 < (Finset.univ.filter fun j => a j = r m).card := by
      rw [← hcount]
      exact Finset.card_pos.mpr ⟨m, by simp⟩
    obtain ⟨j, hj⟩ := Finset.card_pos.mp hpos
    exact ⟨j, (Finset.mem_filter.mp hj).2⟩
  choose f hf using hex
  have hsurj : Function.Surjective f := by
    intro j
    have hpos : 0 < (Finset.univ.filter fun m => r m = a j).card := by
      rw [hcount]
      exact Finset.card_pos.mpr ⟨j, by simp⟩
    obtain ⟨m, hm⟩ := Finset.card_pos.mp hpos
    exact ⟨m, ha ((hf m).trans (Finset.mem_filter.mp hm).2)⟩
  refine ⟨Equiv.ofBijective f ⟨Finite.injective_iff_surjective.mpr hsurj, hsurj⟩, ?_⟩
  funext m
  exact (hf m).symm

/-! ## The vanishing lemma -/

/-- **The vanishing lemma** (characteristic zero). Let `a` be an injective choice of k indices
(so k ≤ n). An invariant k-linear form that vanishes on the k! reference families, those with
column indices `a` and row indices a rearrangement `a ∘ π` of them, vanishes identically. -/
theorem eq_zero_of_reference {T : MultilinearMap K (fun _ : Fin k => M) K} (hT : IsInvariant T)
    {a : Fin k → Fin n} (ha : Function.Injective a)
    (href : ∀ π : Equiv.Perm (Fin k), unitVal T (a ∘ π) a = 0) : T = 0 := by
  -- over the reference columns, every row pattern vanishes
  have H0 : ∀ r, unitVal T r a = 0 := by
    intro r
    by_contra h
    obtain ⟨π, rfl⟩ := exists_perm_of_unitVal_ne_zero hT ha r h
    exact h (href π)
  -- move the columns away from the reference columns, one slot at a time
  have P : ∀ m : ℕ, m ≤ k → ∀ c : Fin k → Fin n, (∀ s : Fin k, m ≤ s.val → c s = a s) →
      ∀ r, unitVal T r c = 0 := by
    intro m
    induction m with
    | zero =>
      intro _ c hc r
      have hca : c = a := funext fun s => hc s (Nat.zero_le _)
      rw [hca]
      exact H0 r
    | succ m ih =>
      intro hm c hc r
      have ih' := ih (Nat.le_of_succ_le hm)
      have hc' : ∀ s : Fin k, m ≤ s.val →
          Function.update c ⟨m, hm⟩ (a ⟨m, hm⟩) s = a s := by
        intro s hs
        by_cases e : s = ⟨m, hm⟩
        · subst e; simp
        · rw [Function.update_of_ne e]
          refine hc s ?_
          have : s.val ≠ m := fun h => e (Fin.ext h)
          omega
      have rel := unit_relation hT (a ⟨m, hm⟩) (c ⟨m, hm⟩) r
        (Function.update c ⟨m, hm⟩ (a ⟨m, hm⟩))
      have h1 : ∀ s : Fin k, (if c ⟨m, hm⟩ = r s then
          unitVal T (Function.update r s (a ⟨m, hm⟩)) (Function.update c ⟨m, hm⟩ (a ⟨m, hm⟩))
          else (0 : K)) = 0 := by
        intro s
        rw [ih' _ hc']
        simp
      simp only [h1, zero_sub] at rel
      rw [Finset.sum_neg_distrib, neg_eq_zero, Finset.sum_eq_single ⟨m, hm⟩] at rel
      · simpa using rel
      · intro s _ hs
        by_cases hcs : Function.update c ⟨m, hm⟩ (a ⟨m, hm⟩) s = a ⟨m, hm⟩
        · rw [if_pos hcs]
          apply ih'
          intro t ht
          have hlt : s.val < m := by
            by_contra hge
            rw [hc' s (not_lt.mp hge)] at hcs
            exact hs (ha hcs)
          have hts : t ≠ s := by
            intro e
            subst e
            omega
          rw [Function.update_of_ne hts]
          exact hc' t ht
        · rw [if_neg hcs]
      · intro h
        exact absurd (Finset.mem_univ _) h
  exact eq_zero_of_unitVal fun r c => P k le_rfl c (fun s hs => absurd s.isLt (not_lt.mpr hs)) r

/-! ## The trace monomials -/

/-- The trace monomial of a permutation σ of the k slots, as a k-linear form:
Σ over index families i of Π_m (X_m)_{i_m, i_{σ m}}. The column index of slot m is contracted with
the row index of slot σ m. For k = 3 and k = 4 the lemmas `traceMonomial₃_…` and `traceMonomial₄_…`
identify it with a product of traces of words, one trace for each cycle of σ. -/
def traceMonomial (σ : Equiv.Perm (Fin k)) : MultilinearMap K (fun _ : Fin k => M) K :=
  ∑ i : Fin k → Fin n, (MultilinearMap.mkPiAlgebra K (Fin k) K).compLinearMap
    (fun m => Matrix.entryLinearMap K K (i m) (i (σ m)))

omit [CharZero K] in
/-- The defining formula of the trace monomial. -/
lemma traceMonomial_apply (σ : Equiv.Perm (Fin k)) (X : Fin k → M) :
    traceMonomial σ X = ∑ i : Fin k → Fin n, ∏ m, X m (i m) (i (σ m)) := by
  simp [traceMonomial, MultilinearMap.sum_apply]

omit [CharZero K] in
/-- On a family of matrix units the trace monomial of σ is 1 if c = r ∘ σ and 0 otherwise. -/
lemma traceMonomial_unitFam (σ : Equiv.Perm (Fin k)) (r c : Fin k → Fin n) :
    traceMonomial σ (unitFam (K := K) r c) = if c = r ∘ σ then 1 else 0 := by
  rw [traceMonomial_apply]
  have e : ∀ i : Fin k → Fin n, ∏ m, unitFam (K := K) r c m (i m) (i (σ m))
      = if ∀ m, r m = i m ∧ c m = i (σ m) then 1 else 0 := by
    intro i
    have h := Fintype.prod_boole (M₀ := K) (p := fun m => r m = i m ∧ c m = i (σ m))
    refine h.trans ?_
    by_cases H : ∀ m, r m = i m ∧ c m = i (σ m)
    · rw [if_pos H, if_pos H]
    · rw [if_neg H, if_neg H]
  rw [Finset.sum_congr rfl fun i _ => e i, Finset.sum_eq_single r]
  · by_cases h : c = r ∘ σ
    · rw [if_pos h, if_pos]
      intro m
      exact ⟨rfl, congrFun h m⟩
    · rw [if_neg h, if_neg]
      intro h'
      exact h (funext fun m => (h' m).2)
  · intro i _ hi
    rw [if_neg]
    intro h'
    exact hi (funext fun m => ((h' m).1).symm)
  · intro h
    exact absurd (Finset.mem_univ _) h

omit [CharZero K] in
/-- Multiplying slot `m` on the right by A: the product of entries of the updated family is a sum
over one new index t, which replaces the column index of slot `m`. -/
lemma prod_update_mul_right (X : Fin k → M) (m : Fin k) (A : M) (i j : Fin k → Fin n) :
    ∏ s, (Function.update X m (X m * A)) s (i s) (j s)
      = ∑ t, A t (j m) * ∏ s, X s (i s) (Function.update j m t s) := by
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ m), Function.update_self,
    Matrix.mul_apply, Finset.sum_mul]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [← Finset.mul_prod_erase Finset.univ (fun s => X s (i s) (Function.update j m t s))
    (Finset.mem_univ m), Function.update_self]
  have e : ∏ s ∈ Finset.univ.erase m, Function.update X m (X m * A) s (i s) (j s)
      = ∏ s ∈ Finset.univ.erase m, X s (i s) (Function.update j m t s) :=
    Finset.prod_congr rfl fun s hs => by
      rw [Function.update_of_ne (Finset.ne_of_mem_erase hs),
        Function.update_of_ne (Finset.ne_of_mem_erase hs)]
  rw [e]
  ring

omit [CharZero K] in
/-- Multiplying slot `m` on the left by A: the product of entries of the updated family is a sum
over one new index t, which replaces the row index of slot `m`. -/
lemma prod_update_mul_left (X : Fin k → M) (m : Fin k) (A : M) (i j : Fin k → Fin n) :
    ∏ s, (Function.update X m (A * X m)) s (i s) (j s)
      = ∑ t, A (i m) t * ∏ s, X s (Function.update i m t s) (j s) := by
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ m), Function.update_self,
    Matrix.mul_apply, Finset.sum_mul]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [← Finset.mul_prod_erase Finset.univ (fun s => X s (Function.update i m t s) (j s))
    (Finset.mem_univ m), Function.update_self]
  have e : ∏ s ∈ Finset.univ.erase m, Function.update X m (A * X m) s (i s) (j s)
      = ∏ s ∈ Finset.univ.erase m, X s (Function.update i m t s) (j s) :=
    Finset.prod_congr rfl fun s hs => by
      rw [Function.update_of_ne (Finset.ne_of_mem_erase hs),
        Function.update_of_ne (Finset.ne_of_mem_erase hs)]
  rw [e]
  ring

omit [CharZero K] in
/-- Reindexing a double sum over an index family i and one extra index t: exchange t with the
value of i at slot `l`. -/
lemma sum_update_swap (l : Fin k) (G : (Fin k → Fin n) → Fin n → K) :
    ∑ i, ∑ t, G i t = ∑ i, ∑ t, G (Function.update i l t) (i l) := by
  have hinv : Function.Involutive
      (fun x : (Fin k → Fin n) × Fin n => (Function.update x.1 l x.2, x.1 l)) := by
    intro x
    simp
  rw [← Fintype.sum_prod_type', ← Fintype.sum_prod_type']
  exact (Equiv.sum_comp hinv.toPerm (fun x : (Fin k → Fin n) × Fin n => G x.1 x.2)).symm

omit [CharZero K] in
/-- In the trace monomial of σ, multiplying slot `m` on the right by A is the same as multiplying
slot `σ m` on the left by A: the column index of slot `m` is the row index of slot `σ m`. -/
lemma traceMonomial_update_mul_right (σ : Equiv.Perm (Fin k)) (A : M) (X : Fin k → M)
    (m : Fin k) :
    traceMonomial σ (Function.update X m (X m * A))
      = traceMonomial σ (Function.update X (σ m) (A * X (σ m))) := by
  rw [traceMonomial_apply, traceMonomial_apply]
  have eR : ∀ i : Fin k → Fin n, ∏ s, (Function.update X m (X m * A)) s (i s) (i (σ s))
      = ∑ t, A t (i (σ m)) * ∏ s, X s (i s) (Function.update (fun s => i (σ s)) m t s) :=
    fun i => prod_update_mul_right X m A i (fun s => i (σ s))
  have eL : ∀ i : Fin k → Fin n,
      ∏ s, (Function.update X (σ m) (A * X (σ m))) s (i s) (i (σ s))
      = ∑ t, A (i (σ m)) t * ∏ s, X s (Function.update i (σ m) t s) (i (σ s)) :=
    fun i => prod_update_mul_left X (σ m) A i (fun s => i (σ s))
  rw [Finset.sum_congr rfl fun i _ => eR i, Finset.sum_congr rfl fun i _ => eL i,
    sum_update_swap (σ m)
      (fun i t => A (i (σ m)) t * ∏ s, X s (Function.update i (σ m) t s) (i (σ s)))]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun t _ => ?_
  rw [Function.update_self, Function.update_idem, Function.update_eq_self]
  congr 1
  refine Finset.prod_congr rfl fun s _ => ?_
  by_cases h : s = m
  · subst h
    rw [Function.update_self, Function.update_self]
  · rw [Function.update_of_ne h, Function.update_of_ne (fun e => h (σ.injective e))]

omit [CharZero K] in
/-- Every trace monomial is invariant. -/
lemma traceMonomial_isInvariant (σ : Equiv.Perm (Fin k)) :
    IsInvariant (traceMonomial σ : MultilinearMap K (fun _ : Fin k => M) K) := by
  intro A X
  have e : ∀ m, traceMonomial σ (Function.update X m (A * X m - X m * A))
      = traceMonomial σ (Function.update X m (A * X m))
        - traceMonomial σ (Function.update X (σ m) (A * X (σ m))) := by
    intro m
    rw [MultilinearMap.map_update_sub, traceMonomial_update_mul_right]
  rw [Finset.sum_congr rfl fun m _ => e m, Finset.sum_sub_distrib,
    Equiv.sum_comp σ (fun m => traceMonomial σ (Function.update X m (A * X m))), sub_self]

omit [CharZero K] in
/-- The difference of two invariant forms is invariant. -/
lemma IsInvariant.sub {T S : MultilinearMap K (fun _ : Fin k => M) K} (hT : IsInvariant T)
    (hS : IsInvariant S) : IsInvariant (T - S) := by
  intro A X
  simp only [MultilinearMap.sub_apply, Finset.sum_sub_distrib, hT A X, hS A X, sub_zero]

omit [CharZero K] in
/-- A scalar multiple of an invariant form is invariant. -/
lemma IsInvariant.smul {T : MultilinearMap K (fun _ : Fin k => M) K} (hT : IsInvariant T)
    (c : K) : IsInvariant (c • T) := by
  intro A X
  simp only [MultilinearMap.smul_apply, ← Finset.smul_sum, hT A X, smul_zero]

omit [CharZero K] in
/-- A finite sum of invariant forms is invariant. -/
lemma isInvariant_sum {ι : Type*} (s : Finset ι)
    (f : ι → MultilinearMap K (fun _ : Fin k => M) K) (h : ∀ i ∈ s, IsInvariant (f i)) :
    IsInvariant (∑ i ∈ s, f i) := by
  intro A X
  simp only [MultilinearMap.sum_apply]
  rw [Finset.sum_comm]
  exact Finset.sum_eq_zero fun i hi => h i hi A X

/-! ## The reference families -/

omit [CharZero K] in
/-- On the reference family with columns `a` (injective) and rows `a ∘ π`, the trace monomial of
σ is 1 if σ = π⁻¹ and 0 otherwise. -/
lemma traceMonomial_reference {a : Fin k → Fin n} (ha : Function.Injective a)
    (σ π : Equiv.Perm (Fin k)) :
    traceMonomial σ (unitFam (K := K) (a ∘ π) a) = if σ = π⁻¹ then 1 else 0 := by
  rw [traceMonomial_unitFam]
  have e : a = (a ∘ π) ∘ σ ↔ σ = π⁻¹ := by
    constructor
    · intro h
      refine Equiv.ext fun s => ?_
      exact Equiv.Perm.eq_inv_iff_eq.mpr (ha (congrFun h s)).symm
    · intro h
      subst h
      funext s
      simp
  simp only [e]

omit [CharZero K] in
/-- A combination Σ_σ g_σ · (trace monomial of σ), evaluated on the reference family with rows
`a ∘ π`, returns the coefficient of π⁻¹. -/
lemma sum_smul_traceMonomial_reference {a : Fin k → Fin n} (ha : Function.Injective a)
    (g : Equiv.Perm (Fin k) → K) (π : Equiv.Perm (Fin k)) :
    (∑ σ, g σ • traceMonomial σ : MultilinearMap K (fun _ : Fin k => M) K)
      (unitFam (a ∘ π) a) = g π⁻¹ := by
  simp only [MultilinearMap.sum_apply, MultilinearMap.smul_apply, traceMonomial_reference ha,
    smul_eq_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true]

/-! ## The classification at every order k ≤ n -/

/-- **The classification at order k.** For k ≤ n (characteristic zero), a k-linear form on Mₙ(K)
invariant under every matching is a linear combination of the k! trace monomials, one for each
permutation of the k slots. -/
theorem invariant_multilinear_classification (hkn : k ≤ n)
    (T : MultilinearMap K (fun _ : Fin k => M) K) (hT : IsInvariant T) :
    ∃ c : Equiv.Perm (Fin k) → K, T = ∑ σ, c σ • traceMonomial σ := by
  have ha : Function.Injective (Fin.castLE hkn) := Fin.castLE_injective hkn
  refine ⟨fun σ => unitVal T (Fin.castLE hkn ∘ ⇑σ⁻¹) (Fin.castLE hkn), ?_⟩
  have hD : IsInvariant (T - ∑ σ : Equiv.Perm (Fin k),
      unitVal T (Fin.castLE hkn ∘ ⇑σ⁻¹) (Fin.castLE hkn) • traceMonomial σ) :=
    hT.sub (isInvariant_sum _ _ fun σ _ => (traceMonomial_isInvariant σ).smul _)
  have key := eq_zero_of_reference hD ha (fun π => by
    simp only [unitVal, MultilinearMap.sub_apply]
    rw [sum_smul_traceMonomial_reference ha, inv_inv, sub_self])
  exact sub_eq_zero.mp key

omit [CharZero K] in
/-- **Independence.** For k ≤ n the k! trace monomials are linearly independent, so the
coefficients in the classification are unique. -/
theorem traceMonomial_independent (hkn : k ≤ n) :
    LinearIndependent K
      (traceMonomial : Equiv.Perm (Fin k) → MultilinearMap K (fun _ : Fin k => M) K) := by
  rw [Fintype.linearIndependent_iff]
  intro g hg σ
  have h := sum_smul_traceMonomial_reference (K := K) (Fin.castLE_injective hkn) g σ⁻¹
  rw [hg, inv_inv] at h
  exact h.symm

/-! ## Nested sums over three and four indices

Helper lemmas that turn the sum over index families `Fin 4 → Fin n` (or `Fin 3 → Fin n`) into
nested sums, reorder nested sums, and split them into products. They are used only to identify
the trace monomials at orders three and four with explicit products of traces of words. -/

omit [CharZero K] in
/-- A sum over index families of length m + 1 splits off the first index. -/
lemma sum_fin_succ {m : ℕ} (f : (Fin (m + 1) → Fin n) → K) :
    ∑ i, f i = ∑ x, ∑ j : Fin m → Fin n, f (Fin.cons x j) := by
  rw [← Fintype.sum_prod_type']
  exact (Equiv.sum_comp (Fin.consEquiv fun _ => Fin n) f).symm

omit [CharZero K] in
/-- A sum over index families of length three is a triple sum. -/
lemma sum_fin_three (f : (Fin 3 → Fin n) → K) :
    ∑ i, f i = ∑ a, ∑ b, ∑ c, f ![a, b, c] := by
  rw [sum_fin_succ]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [sum_fin_succ]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [sum_fin_succ]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [Fintype.sum_unique]
  exact congrArg (fun z => f (Fin.cons a (Fin.cons b (Fin.cons c z)))) (Subsingleton.elim _ _)

omit [CharZero K] in
/-- A sum over index families of length four is a fourfold sum. -/
lemma sum_fin_four (f : (Fin 4 → Fin n) → K) :
    ∑ i, f i = ∑ a, ∑ b, ∑ c, ∑ d, f ![a, b, c, d] := by
  rw [sum_fin_succ]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [sum_fin_succ]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [sum_fin_succ]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [sum_fin_succ]
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [Fintype.sum_unique]
  exact congrArg (fun z => f (Fin.cons a (Fin.cons b (Fin.cons c (Fin.cons d z)))))
    (Subsingleton.elim _ _)

omit [CharZero K] in
/-- tr W = Σ_a W_aa. -/
lemma trace_sum₁ (W : M) : W.trace = ∑ a, W a a := rfl

omit [CharZero K] in
/-- tr(WX) = Σ_ab W_ab X_ba. -/
lemma trace_sum₂ (W X : M) : (W * X).trace = ∑ a, ∑ b, W a b * X b a := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]

omit [CharZero K] in
/-- tr(WXY) = Σ_abc W_ab X_bc Y_ca. -/
lemma trace_sum₃ (W X Y : M) :
    (W * X * Y).trace = ∑ a, ∑ b, ∑ c, W a b * X b c * Y c a := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Finset.sum_mul]
  exact Finset.sum_congr rfl fun a _ => Finset.sum_comm

omit [CharZero K] in
/-- Exchange the first two of three nested sums. -/
lemma sum3_swap01 (F : Fin n → Fin n → Fin n → K) :
    ∑ a, ∑ b, ∑ c, F a b c = ∑ b, ∑ a, ∑ c, F a b c :=
  Finset.sum_comm

omit [CharZero K] in
/-- Exchange the last two of three nested sums. -/
lemma sum3_swap12 (F : Fin n → Fin n → Fin n → K) :
    ∑ a, ∑ b, ∑ c, F a b c = ∑ a, ∑ c, ∑ b, F a b c :=
  Finset.sum_congr rfl fun _ _ => Finset.sum_comm

omit [CharZero K] in
/-- Three nested sums with pointwise equal summands are equal. -/
lemma sum3_congr {F G : Fin n → Fin n → Fin n → K} (h : ∀ a b c, F a b c = G a b c) :
    ∑ a, ∑ b, ∑ c, F a b c = ∑ a, ∑ b, ∑ c, G a b c :=
  Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
    Finset.sum_congr rfl fun c _ => h a b c

omit [CharZero K] in
/-- A triple sum of a product f(a,b)·g(c) is the product of the two sums. -/
lemma sum3_factor_21 (f : Fin n → Fin n → K) (g : Fin n → K) :
    ∑ a, ∑ b, ∑ c, f a b * g c = (∑ a, ∑ b, f a b) * ∑ c, g c := by
  simp only [← Finset.mul_sum, ← Finset.sum_mul]

omit [CharZero K] in
/-- A triple sum of a product f(a)·g(b)·h(c) is the product of the three sums. -/
lemma sum3_factor_111 (f g h : Fin n → K) :
    ∑ a, ∑ b, ∑ c, f a * g b * h c = (∑ a, f a) * (∑ b, g b) * ∑ c, h c := by
  simp only [← Finset.mul_sum, ← Finset.sum_mul]

omit [CharZero K] in
/-- Exchange the first and second of four nested sums. -/
lemma sum4_swap01 (F : Fin n → Fin n → Fin n → Fin n → K) :
    ∑ a, ∑ b, ∑ c, ∑ d, F a b c d = ∑ b, ∑ a, ∑ c, ∑ d, F a b c d :=
  Finset.sum_comm

omit [CharZero K] in
/-- Exchange the second and third of four nested sums. -/
lemma sum4_swap12 (F : Fin n → Fin n → Fin n → Fin n → K) :
    ∑ a, ∑ b, ∑ c, ∑ d, F a b c d = ∑ a, ∑ c, ∑ b, ∑ d, F a b c d :=
  Finset.sum_congr rfl fun _ _ => Finset.sum_comm

omit [CharZero K] in
/-- Exchange the third and fourth of four nested sums. -/
lemma sum4_swap23 (F : Fin n → Fin n → Fin n → Fin n → K) :
    ∑ a, ∑ b, ∑ c, ∑ d, F a b c d = ∑ a, ∑ b, ∑ d, ∑ c, F a b c d :=
  Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm

omit [CharZero K] in
/-- Four nested sums with pointwise equal summands are equal. -/
lemma sum4_congr {F G : Fin n → Fin n → Fin n → Fin n → K}
    (h : ∀ a b c d, F a b c d = G a b c d) :
    ∑ a, ∑ b, ∑ c, ∑ d, F a b c d = ∑ a, ∑ b, ∑ c, ∑ d, G a b c d :=
  Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
    Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun d _ => h a b c d

omit [CharZero K] in
/-- tr(WXYZ) = Σ_abcd W_ab X_bc Y_cd Z_da. -/
lemma trace_sum₄ (W X Y Z : M) :
    (W * X * Y * Z).trace = ∑ a, ∑ b, ∑ c, ∑ d, W a b * X b c * Y c d * Z d a := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Finset.sum_mul]
  rw [sum4_swap12, sum4_swap23, sum4_swap12]

omit [CharZero K] in
/-- A fourfold sum of a product f(a,b,c)·g(d) is the product of the two sums. -/
lemma sum4_factor_31 (f : Fin n → Fin n → Fin n → K) (g : Fin n → K) :
    ∑ a, ∑ b, ∑ c, ∑ d, f a b c * g d = (∑ a, ∑ b, ∑ c, f a b c) * ∑ d, g d := by
  simp only [← Finset.mul_sum, ← Finset.sum_mul]

omit [CharZero K] in
/-- A fourfold sum of a product f(a,b)·g(c,d) is the product of the two sums. -/
lemma sum4_factor_22 (f g : Fin n → Fin n → K) :
    ∑ a, ∑ b, ∑ c, ∑ d, f a b * g c d = (∑ a, ∑ b, f a b) * ∑ c, ∑ d, g c d := by
  simp only [← Finset.mul_sum, ← Finset.sum_mul]

omit [CharZero K] in
/-- A fourfold sum of a product f(a,b)·g(c)·h(d) is the product of the three sums. -/
lemma sum4_factor_211 (f : Fin n → Fin n → K) (g h : Fin n → K) :
    ∑ a, ∑ b, ∑ c, ∑ d, f a b * g c * h d = (∑ a, ∑ b, f a b) * (∑ c, g c) * ∑ d, h d := by
  simp only [← Finset.mul_sum, ← Finset.sum_mul]

omit [CharZero K] in
/-- A fourfold sum of a product f(a)·g(b)·h(c)·e(d) is the product of the four sums. -/
lemma sum4_factor_1111 (f g h e : Fin n → K) :
    ∑ a, ∑ b, ∑ c, ∑ d, f a * g b * h c * e d
      = (∑ a, f a) * (∑ b, g b) * (∑ c, h c) * ∑ d, e d := by
  simp only [← Finset.mul_sum, ← Finset.sum_mul]

omit [CharZero K] in
/-- The trace monomial at order three as a triple sum, for a permutation σ with values
σ 0 = j₀, σ 1 = j₁, σ 2 = j₂. -/
lemma traceMonomial_three_eq (σ : Equiv.Perm (Fin 3)) (X Y Z : M) (j₀ j₁ j₂ : Fin 3)
    (h₀ : σ 0 = j₀) (h₁ : σ 1 = j₁) (h₂ : σ 2 = j₂) :
    traceMonomial σ ![X, Y, Z] = ∑ a, ∑ b, ∑ c,
      X a (![a, b, c] j₀) * Y b (![a, b, c] j₁) * Z c (![a, b, c] j₂) := by
  subst h₀ h₁ h₂
  rw [traceMonomial_apply, sum_fin_three]
  simp only [Fin.prod_univ_three]
  rfl

omit [CharZero K] in
/-- The trace monomial at order four as a fourfold sum, for a permutation σ with values
σ 0 = j₀, σ 1 = j₁, σ 2 = j₂, σ 3 = j₃. -/
lemma traceMonomial_four_eq (σ : Equiv.Perm (Fin 4)) (W X Y Z : M) (j₀ j₁ j₂ j₃ : Fin 4)
    (h₀ : σ 0 = j₀) (h₁ : σ 1 = j₁) (h₂ : σ 2 = j₂) (h₃ : σ 3 = j₃) :
    traceMonomial σ ![W, X, Y, Z] = ∑ a, ∑ b, ∑ c, ∑ d,
      W a (![a, b, c, d] j₀) * X b (![a, b, c, d] j₁) * Y c (![a, b, c, d] j₂)
        * Z d (![a, b, c, d] j₃) := by
  subst h₀ h₁ h₂ h₃
  rw [traceMonomial_apply, sum_fin_four]
  simp only [Fin.prod_univ_four]
  rfl

/-! ## The 24 trace monomials at order four, as products of traces of words

One lemma for each permutation of the four slots. The permutations are written in cycle notation
`c[…]`; slot 0 holds W, slot 1 holds X, slot 2 holds Y, slot 3 holds Z. A cycle (m₁ m₂ … m_r)
contributes the trace of the word X_{m₁} X_{m₂} ⋯ X_{m_r}. -/

omit [CharZero K] in
/-- The trace monomial of the 4-cycle (0 1 2 3) is tr(WXYZ). -/
theorem traceMonomial₄_c0123 (W X Y Z : M) :
    traceMonomial (c[0, 1, 2, 3] : Equiv.Perm (Fin 4)) ![W, X, Y, Z]
      = (W * X * Y * Z).trace := by
  calc traceMonomial (c[0, 1, 2, 3] : Equiv.Perm (Fin 4)) ![W, X, Y, Z]
      = ∑ a, ∑ b, ∑ c, ∑ d, W a b * X b c * Y c d * Z d a :=
        traceMonomial_four_eq _ W X Y Z 1 2 3 0
          (by decide) (by decide) (by decide) (by decide)
    _ = (W * X * Y * Z).trace :=
        (trace_sum₄ W X Y Z).symm

omit [CharZero K] in
/-- The trace monomial of the 4-cycle (0 1 3 2) is tr(WXZY). -/
theorem traceMonomial₄_c0132 (W X Y Z : M) :
    traceMonomial (c[0, 1, 3, 2] : Equiv.Perm (Fin 4)) ![W, X, Y, Z]
      = (W * X * Z * Y).trace := by
  calc traceMonomial (c[0, 1, 3, 2] : Equiv.Perm (Fin 4)) ![W, X, Y, Z]
      = ∑ a, ∑ b, ∑ c, ∑ d, W a b * X b d * Y c a * Z d c :=
        traceMonomial_four_eq _ W X Y Z 1 3 0 2
          (by decide) (by decide) (by decide) (by decide)
    _ = ∑ a, ∑ b, ∑ d, ∑ c, W a b * X b d * Y c a * Z d c :=
        sum4_swap23 fun a b c d => W a b * X b d * Y c a * Z d c
    _ = ∑ a, ∑ b, ∑ d, ∑ c, W a b * X b d * Z d c * Y c a :=
        sum4_congr fun a b d c => by ring
    _ = (W * X * Z * Y).trace :=
        (trace_sum₄ W X Z Y).symm

omit [CharZero K] in
/-- The trace monomial of the 4-cycle (0 2 1 3) is tr(WYXZ). -/
theorem traceMonomial₄_c0213 (W X Y Z : M) :
    traceMonomial (c[0, 2, 1, 3] : Equiv.Perm (Fin 4)) ![W, X, Y, Z]
      = (W * Y * X * Z).trace := by
  calc traceMonomial (c[0, 2, 1, 3] : Equiv.Perm (Fin 4)) ![W, X, Y, Z]
      = ∑ a, ∑ b, ∑ c, ∑ d, W a c * X b d * Y c b * Z d a :=
        traceMonomial_four_eq _ W X Y Z 2 3 1 0
          (by decide) (by decide) (by decide) (by decide)
    _ = ∑ a, ∑ c, ∑ b, ∑ d, W a c * X b d * Y c b * Z d a :=
        sum4_swap12 fun a b c d => W a c * X b d * Y c b * Z d a
    _ = ∑ a, ∑ c, ∑ b, ∑ d, W a c * Y c b * X b d * Z d a :=
        sum4_congr fun a c b d => by ring
    _ = (W * Y * X * Z).trace :=
        (trace_sum₄ W Y X Z).symm

omit [CharZero K] in
/-- The trace monomial of the 4-cycle (0 2 3 1) is tr(WYZX). -/
theorem traceMonomial₄_c0231 (W X Y Z : M) :
    traceMonomial (c[0, 2, 3, 1] : Equiv.Perm (Fin 4)) ![W, X, Y, Z]
      = (W * Y * Z * X).trace := by
  calc traceMonomial (c[0, 2, 3, 1] : Equiv.Perm (Fin 4)) ![W, X, Y, Z]
      = ∑ a, ∑ b, ∑ c, ∑ d, W a c * X b a * Y c d * Z d b :=
        traceMonomial_four_eq _ W X Y Z 2 0 3 1
          (by decide) (by decide) (by decide) (by decide)
    _ = ∑ a, ∑ c, ∑ b, ∑ d, W a c * X b a * Y c d * Z d b :=
        sum4_swap12 fun a b c d => W a c * X b a * Y c d * Z d b
    _ = ∑ a, ∑ c, ∑ d, ∑ b, W a c * X b a * Y c d * Z d b :=
        sum4_swap23 fun a c b d => W a c * X b a * Y c d * Z d b
    _ = ∑ a, ∑ c, ∑ d, ∑ b, W a c * Y c d * Z d b * X b a :=
        sum4_congr fun a c d b => by ring
    _ = (W * Y * Z * X).trace :=
        (trace_sum₄ W Y Z X).symm

omit [CharZero K] in
/-- The trace monomial of the 4-cycle (0 3 1 2) is tr(WZXY). -/
theorem traceMonomial₄_c0312 (W X Y Z : M) :
    traceMonomial (c[0, 3, 1, 2] : Equiv.Perm (Fin 4)) ![W, X, Y, Z]
      = (W * Z * X * Y).trace := by
  calc traceMonomial (c[0, 3, 1, 2] : Equiv.Perm (Fin 4)) ![W, X, Y, Z]
      = ∑ a, ∑ b, ∑ c, ∑ d, W a d * X b c * Y c a * Z d b :=
        traceMonomial_four_eq _ W X Y Z 3 2 0 1
          (by decide) (by decide) (by decide) (by decide)
    _ = ∑ a, ∑ b, ∑ d, ∑ c, W a d * X b c * Y c a * Z d b :=
        sum4_swap23 fun a b c d => W a d * X b c * Y c a * Z d b
    _ = ∑ a, ∑ d, ∑ b, ∑ c, W a d * X b c * Y c a * Z d b :=
        sum4_swap12 fun a b d c => W a d * X b c * Y c a * Z d b
    _ = ∑ a, ∑ d, ∑ b, ∑ c, W a d * Z d b * X b c * Y c a :=
        sum4_congr fun a d b c => by ring
    _ = (W * Z * X * Y).trace :=
        (trace_sum₄ W Z X Y).symm

omit [CharZero K] in
/-- The trace monomial of the 4-cycle (0 3 2 1) is tr(WZYX). -/
theorem traceMonomial₄_c0321 (W X Y Z : M) :
    traceMonomial (c[0, 3, 2, 1] : Equiv.Perm (Fin 4)) ![W, X, Y, Z]
      = (W * Z * Y * X).trace := by
  calc traceMonomial (c[0, 3, 2, 1] : Equiv.Perm (Fin 4)) ![W, X, Y, Z]
      = ∑ a, ∑ b, ∑ c, ∑ d, W a d * X b a * Y c b * Z d c :=
        traceMonomial_four_eq _ W X Y Z 3 0 1 2
          (by decide) (by decide) (by decide) (by decide)
    _ = ∑ a, ∑ b, ∑ d, ∑ c, W a d * X b a * Y c b * Z d c :=
        sum4_swap23 fun a b c d => W a d * X b a * Y c b * Z d c
    _ = ∑ a, ∑ d, ∑ b, ∑ c, W a d * X b a * Y c b * Z d c :=
        sum4_swap12 fun a b d c => W a d * X b a * Y c b * Z d c
    _ = ∑ a, ∑ d, ∑ c, ∑ b, W a d * X b a * Y c b * Z d c :=
        sum4_swap23 fun a d b c => W a d * X b a * Y c b * Z d c
    _ = ∑ a, ∑ d, ∑ c, ∑ b, W a d * Z d c * Y c b * X b a :=
        sum4_congr fun a d c b => by ring
    _ = (W * Z * Y * X).trace :=
        (trace_sum₄ W Z Y X).symm

omit [CharZero K] in
/-- The trace monomial of the 3-cycle (0 1 2) is tr(WXY)·tr(Z). -/
theorem traceMonomial₄_c012 (W X Y Z : M) :
    traceMonomial (c[0, 1, 2] : Equiv.Perm (Fin 4)) ![W, X, Y, Z]
      = (W * X * Y).trace * Z.trace := by
  calc traceMonomial (c[0, 1, 2] : Equiv.Perm (Fin 4)) ![W, X, Y, Z]
      = ∑ a, ∑ b, ∑ c, ∑ d, W a b * X b c * Y c a * Z d d :=
        traceMonomial_four_eq _ W X Y Z 1 2 0 3
          (by decide) (by decide) (by decide) (by decide)
    _ = (∑ a, ∑ b, ∑ c, W a b * X b c * Y c a) * ∑ d, Z d d :=
        sum4_factor_31
          (fun a b c => W a b * X b c * Y c a)
          (fun d => Z d d)
    _ = (W * X * Y).trace * Z.trace := by
        rw [trace_sum₃ W X Y, trace_sum₁ Z]

omit [CharZero K] in
/-- The trace monomial of the 3-cycle (0 2 1) is tr(WYX)·tr(Z). -/
theorem traceMonomial₄_c021 (W X Y Z : M) :
    traceMonomial (c[0, 2, 1] : Equiv.Perm (Fin 4)) ![W, X, Y, Z]
      = (W * Y * X).trace * Z.trace := by
  calc traceMonomial (c[0, 2, 1] : Equiv.Perm (Fin 4)) ![W, X, Y, Z]
      = ∑ a, ∑ b, ∑ c, ∑ d, W a c * X b a * Y c b * Z d d :=
        traceMonomial_four_eq _ W X Y Z 2 0 1 3
          (by decide) (by decide) (by decide) (by decide)
    _ = ∑ a, ∑ c, ∑ b, ∑ d, W a c * X b a * Y c b * Z d d :=
        sum4_swap12 fun a b c d => W a c * X b a * Y c b * Z d d
    _ = ∑ a, ∑ c, ∑ b, ∑ d, W a c * Y c b * X b a * Z d d :=
        sum4_congr fun a c b d => by ring
    _ = (∑ a, ∑ c, ∑ b, W a c * Y c b * X b a) * ∑ d, Z d d :=
        sum4_factor_31
          (fun a c b => W a c * Y c b * X b a)
          (fun d => Z d d)
    _ = (W * Y * X).trace * Z.trace := by
        rw [trace_sum₃ W Y X, trace_sum₁ Z]

omit [CharZero K] in
/-- The trace monomial of the 3-cycle (0 1 3) is tr(WXZ)·tr(Y). -/
theorem traceMonomial₄_c013 (W X Y Z : M) :
    traceMonomial (c[0, 1, 3] : Equiv.Perm (Fin 4)) ![W, X, Y, Z]
      = (W * X * Z).trace * Y.trace := by
  calc traceMonomial (c[0, 1, 3] : Equiv.Perm (Fin 4)) ![W, X, Y, Z]
      = ∑ a, ∑ b, ∑ c, ∑ d, W a b * X b d * Y c c * Z d a :=
        traceMonomial_four_eq _ W X Y Z 1 3 2 0
          (by decide) (by decide) (by decide) (by decide)
    _ = ∑ a, ∑ b, ∑ d, ∑ c, W a b * X b d * Y c c * Z d a :=
        sum4_swap23 fun a b c d => W a b * X b d * Y c c * Z d a
    _ = ∑ a, ∑ b, ∑ d, ∑ c, W a b * X b d * Z d a * Y c c :=
        sum4_congr fun a b d c => by ring
    _ = (∑ a, ∑ b, ∑ d, W a b * X b d * Z d a) * ∑ c, Y c c :=
        sum4_factor_31
          (fun a b d => W a b * X b d * Z d a)
          (fun c => Y c c)
    _ = (W * X * Z).trace * Y.trace := by
        rw [trace_sum₃ W X Z, trace_sum₁ Y]

omit [CharZero K] in
/-- The trace monomial of the 3-cycle (0 3 1) is tr(WZX)·tr(Y). -/
theorem traceMonomial₄_c031 (W X Y Z : M) :
    traceMonomial (c[0, 3, 1] : Equiv.Perm (Fin 4)) ![W, X, Y, Z]
      = (W * Z * X).trace * Y.trace := by
  calc traceMonomial (c[0, 3, 1] : Equiv.Perm (Fin 4)) ![W, X, Y, Z]
      = ∑ a, ∑ b, ∑ c, ∑ d, W a d * X b a * Y c c * Z d b :=
        traceMonomial_four_eq _ W X Y Z 3 0 2 1
          (by decide) (by decide) (by decide) (by decide)
    _ = ∑ a, ∑ b, ∑ d, ∑ c, W a d * X b a * Y c c * Z d b :=
        sum4_swap23 fun a b c d => W a d * X b a * Y c c * Z d b
    _ = ∑ a, ∑ d, ∑ b, ∑ c, W a d * X b a * Y c c * Z d b :=
        sum4_swap12 fun a b d c => W a d * X b a * Y c c * Z d b
    _ = ∑ a, ∑ d, ∑ b, ∑ c, W a d * Z d b * X b a * Y c c :=
        sum4_congr fun a d b c => by ring
    _ = (∑ a, ∑ d, ∑ b, W a d * Z d b * X b a) * ∑ c, Y c c :=
        sum4_factor_31
          (fun a d b => W a d * Z d b * X b a)
          (fun c => Y c c)
    _ = (W * Z * X).trace * Y.trace := by
        rw [trace_sum₃ W Z X, trace_sum₁ Y]

omit [CharZero K] in
/-- The trace monomial of the 3-cycle (0 2 3) is tr(WYZ)·tr(X). -/
theorem traceMonomial₄_c023 (W X Y Z : M) :
    traceMonomial (c[0, 2, 3] : Equiv.Perm (Fin 4)) ![W, X, Y, Z]
      = (W * Y * Z).trace * X.trace := by
  calc traceMonomial (c[0, 2, 3] : Equiv.Perm (Fin 4)) ![W, X, Y, Z]
      = ∑ a, ∑ b, ∑ c, ∑ d, W a c * X b b * Y c d * Z d a :=
        traceMonomial_four_eq _ W X Y Z 2 1 3 0
          (by decide) (by decide) (by decide) (by decide)
    _ = ∑ a, ∑ c, ∑ b, ∑ d, W a c * X b b * Y c d * Z d a :=
        sum4_swap12 fun a b c d => W a c * X b b * Y c d * Z d a
    _ = ∑ a, ∑ c, ∑ d, ∑ b, W a c * X b b * Y c d * Z d a :=
        sum4_swap23 fun a c b d => W a c * X b b * Y c d * Z d a
    _ = ∑ a, ∑ c, ∑ d, ∑ b, W a c * Y c d * Z d a * X b b :=
        sum4_congr fun a c d b => by ring
    _ = (∑ a, ∑ c, ∑ d, W a c * Y c d * Z d a) * ∑ b, X b b :=
        sum4_factor_31
          (fun a c d => W a c * Y c d * Z d a)
          (fun b => X b b)
    _ = (W * Y * Z).trace * X.trace := by
        rw [trace_sum₃ W Y Z, trace_sum₁ X]

omit [CharZero K] in
/-- The trace monomial of the 3-cycle (0 3 2) is tr(WZY)·tr(X). -/
theorem traceMonomial₄_c032 (W X Y Z : M) :
    traceMonomial (c[0, 3, 2] : Equiv.Perm (Fin 4)) ![W, X, Y, Z]
      = (W * Z * Y).trace * X.trace := by
  calc traceMonomial (c[0, 3, 2] : Equiv.Perm (Fin 4)) ![W, X, Y, Z]
      = ∑ a, ∑ b, ∑ c, ∑ d, W a d * X b b * Y c a * Z d c :=
        traceMonomial_four_eq _ W X Y Z 3 1 0 2
          (by decide) (by decide) (by decide) (by decide)
    _ = ∑ a, ∑ b, ∑ d, ∑ c, W a d * X b b * Y c a * Z d c :=
        sum4_swap23 fun a b c d => W a d * X b b * Y c a * Z d c
    _ = ∑ a, ∑ d, ∑ b, ∑ c, W a d * X b b * Y c a * Z d c :=
        sum4_swap12 fun a b d c => W a d * X b b * Y c a * Z d c
    _ = ∑ a, ∑ d, ∑ c, ∑ b, W a d * X b b * Y c a * Z d c :=
        sum4_swap23 fun a d b c => W a d * X b b * Y c a * Z d c
    _ = ∑ a, ∑ d, ∑ c, ∑ b, W a d * Z d c * Y c a * X b b :=
        sum4_congr fun a d c b => by ring
    _ = (∑ a, ∑ d, ∑ c, W a d * Z d c * Y c a) * ∑ b, X b b :=
        sum4_factor_31
          (fun a d c => W a d * Z d c * Y c a)
          (fun b => X b b)
    _ = (W * Z * Y).trace * X.trace := by
        rw [trace_sum₃ W Z Y, trace_sum₁ X]

omit [CharZero K] in
/-- The trace monomial of the 3-cycle (1 2 3) is tr(XYZ)·tr(W). -/
theorem traceMonomial₄_c123 (W X Y Z : M) :
    traceMonomial (c[1, 2, 3] : Equiv.Perm (Fin 4)) ![W, X, Y, Z]
      = (X * Y * Z).trace * W.trace := by
  calc traceMonomial (c[1, 2, 3] : Equiv.Perm (Fin 4)) ![W, X, Y, Z]
      = ∑ a, ∑ b, ∑ c, ∑ d, W a a * X b c * Y c d * Z d b :=
        traceMonomial_four_eq _ W X Y Z 0 2 3 1
          (by decide) (by decide) (by decide) (by decide)
    _ = ∑ b, ∑ a, ∑ c, ∑ d, W a a * X b c * Y c d * Z d b :=
        sum4_swap01 fun a b c d => W a a * X b c * Y c d * Z d b
    _ = ∑ b, ∑ c, ∑ a, ∑ d, W a a * X b c * Y c d * Z d b :=
        sum4_swap12 fun b a c d => W a a * X b c * Y c d * Z d b
    _ = ∑ b, ∑ c, ∑ d, ∑ a, W a a * X b c * Y c d * Z d b :=
        sum4_swap23 fun b c a d => W a a * X b c * Y c d * Z d b
    _ = ∑ b, ∑ c, ∑ d, ∑ a, X b c * Y c d * Z d b * W a a :=
        sum4_congr fun b c d a => by ring
    _ = (∑ b, ∑ c, ∑ d, X b c * Y c d * Z d b) * ∑ a, W a a :=
        sum4_factor_31
          (fun b c d => X b c * Y c d * Z d b)
          (fun a => W a a)
    _ = (X * Y * Z).trace * W.trace := by
        rw [trace_sum₃ X Y Z, trace_sum₁ W]

omit [CharZero K] in
/-- The trace monomial of the 3-cycle (1 3 2) is tr(XZY)·tr(W). -/
theorem traceMonomial₄_c132 (W X Y Z : M) :
    traceMonomial (c[1, 3, 2] : Equiv.Perm (Fin 4)) ![W, X, Y, Z]
      = (X * Z * Y).trace * W.trace := by
  calc traceMonomial (c[1, 3, 2] : Equiv.Perm (Fin 4)) ![W, X, Y, Z]
      = ∑ a, ∑ b, ∑ c, ∑ d, W a a * X b d * Y c b * Z d c :=
        traceMonomial_four_eq _ W X Y Z 0 3 1 2
          (by decide) (by decide) (by decide) (by decide)
    _ = ∑ b, ∑ a, ∑ c, ∑ d, W a a * X b d * Y c b * Z d c :=
        sum4_swap01 fun a b c d => W a a * X b d * Y c b * Z d c
    _ = ∑ b, ∑ a, ∑ d, ∑ c, W a a * X b d * Y c b * Z d c :=
        sum4_swap23 fun b a c d => W a a * X b d * Y c b * Z d c
    _ = ∑ b, ∑ d, ∑ a, ∑ c, W a a * X b d * Y c b * Z d c :=
        sum4_swap12 fun b a d c => W a a * X b d * Y c b * Z d c
    _ = ∑ b, ∑ d, ∑ c, ∑ a, W a a * X b d * Y c b * Z d c :=
        sum4_swap23 fun b d a c => W a a * X b d * Y c b * Z d c
    _ = ∑ b, ∑ d, ∑ c, ∑ a, X b d * Z d c * Y c b * W a a :=
        sum4_congr fun b d c a => by ring
    _ = (∑ b, ∑ d, ∑ c, X b d * Z d c * Y c b) * ∑ a, W a a :=
        sum4_factor_31
          (fun b d c => X b d * Z d c * Y c b)
          (fun a => W a a)
    _ = (X * Z * Y).trace * W.trace := by
        rw [trace_sum₃ X Z Y, trace_sum₁ W]

omit [CharZero K] in
/-- The trace monomial of the double transposition (0 1)(2 3) is tr(WX)·tr(YZ). -/
theorem traceMonomial₄_c01_c23 (W X Y Z : M) :
    traceMonomial (c[0, 1] * c[2, 3] : Equiv.Perm (Fin 4)) ![W, X, Y, Z]
      = (W * X).trace * (Y * Z).trace := by
  calc traceMonomial (c[0, 1] * c[2, 3] : Equiv.Perm (Fin 4)) ![W, X, Y, Z]
      = ∑ a, ∑ b, ∑ c, ∑ d, W a b * X b a * Y c d * Z d c :=
        traceMonomial_four_eq _ W X Y Z 1 0 3 2
          (by decide) (by decide) (by decide) (by decide)
    _ = ∑ a, ∑ b, ∑ c, ∑ d, W a b * X b a * (Y c d * Z d c) :=
        sum4_congr fun a b c d => by ring
    _ = (∑ a, ∑ b, W a b * X b a) * ∑ c, ∑ d, Y c d * Z d c :=
        sum4_factor_22
          (fun a b => W a b * X b a)
          (fun c d => Y c d * Z d c)
    _ = (W * X).trace * (Y * Z).trace := by
        rw [trace_sum₂ W X, trace_sum₂ Y Z]

omit [CharZero K] in
/-- The trace monomial of the double transposition (0 2)(1 3) is tr(WY)·tr(XZ). -/
theorem traceMonomial₄_c02_c13 (W X Y Z : M) :
    traceMonomial (c[0, 2] * c[1, 3] : Equiv.Perm (Fin 4)) ![W, X, Y, Z]
      = (W * Y).trace * (X * Z).trace := by
  calc traceMonomial (c[0, 2] * c[1, 3] : Equiv.Perm (Fin 4)) ![W, X, Y, Z]
      = ∑ a, ∑ b, ∑ c, ∑ d, W a c * X b d * Y c a * Z d b :=
        traceMonomial_four_eq _ W X Y Z 2 3 0 1
          (by decide) (by decide) (by decide) (by decide)
    _ = ∑ a, ∑ c, ∑ b, ∑ d, W a c * X b d * Y c a * Z d b :=
        sum4_swap12 fun a b c d => W a c * X b d * Y c a * Z d b
    _ = ∑ a, ∑ c, ∑ b, ∑ d, W a c * Y c a * (X b d * Z d b) :=
        sum4_congr fun a c b d => by ring
    _ = (∑ a, ∑ c, W a c * Y c a) * ∑ b, ∑ d, X b d * Z d b :=
        sum4_factor_22
          (fun a c => W a c * Y c a)
          (fun b d => X b d * Z d b)
    _ = (W * Y).trace * (X * Z).trace := by
        rw [trace_sum₂ W Y, trace_sum₂ X Z]

omit [CharZero K] in
/-- The trace monomial of the double transposition (0 3)(1 2) is tr(WZ)·tr(XY). -/
theorem traceMonomial₄_c03_c12 (W X Y Z : M) :
    traceMonomial (c[0, 3] * c[1, 2] : Equiv.Perm (Fin 4)) ![W, X, Y, Z]
      = (W * Z).trace * (X * Y).trace := by
  calc traceMonomial (c[0, 3] * c[1, 2] : Equiv.Perm (Fin 4)) ![W, X, Y, Z]
      = ∑ a, ∑ b, ∑ c, ∑ d, W a d * X b c * Y c b * Z d a :=
        traceMonomial_four_eq _ W X Y Z 3 2 1 0
          (by decide) (by decide) (by decide) (by decide)
    _ = ∑ a, ∑ b, ∑ d, ∑ c, W a d * X b c * Y c b * Z d a :=
        sum4_swap23 fun a b c d => W a d * X b c * Y c b * Z d a
    _ = ∑ a, ∑ d, ∑ b, ∑ c, W a d * X b c * Y c b * Z d a :=
        sum4_swap12 fun a b d c => W a d * X b c * Y c b * Z d a
    _ = ∑ a, ∑ d, ∑ b, ∑ c, W a d * Z d a * (X b c * Y c b) :=
        sum4_congr fun a d b c => by ring
    _ = (∑ a, ∑ d, W a d * Z d a) * ∑ b, ∑ c, X b c * Y c b :=
        sum4_factor_22
          (fun a d => W a d * Z d a)
          (fun b c => X b c * Y c b)
    _ = (W * Z).trace * (X * Y).trace := by
        rw [trace_sum₂ W Z, trace_sum₂ X Y]

omit [CharZero K] in
/-- The trace monomial of the transposition (0 1) is tr(WX)·tr(Y)·tr(Z). -/
theorem traceMonomial₄_c01 (W X Y Z : M) :
    traceMonomial (c[0, 1] : Equiv.Perm (Fin 4)) ![W, X, Y, Z]
      = (W * X).trace * Y.trace * Z.trace := by
  calc traceMonomial (c[0, 1] : Equiv.Perm (Fin 4)) ![W, X, Y, Z]
      = ∑ a, ∑ b, ∑ c, ∑ d, W a b * X b a * Y c c * Z d d :=
        traceMonomial_four_eq _ W X Y Z 1 0 2 3
          (by decide) (by decide) (by decide) (by decide)
    _ = (∑ a, ∑ b, W a b * X b a) * (∑ c, Y c c) * ∑ d, Z d d :=
        sum4_factor_211
          (fun a b => W a b * X b a)
          (fun c => Y c c)
          (fun d => Z d d)
    _ = (W * X).trace * Y.trace * Z.trace := by
        rw [trace_sum₂ W X, trace_sum₁ Y, trace_sum₁ Z]

omit [CharZero K] in
/-- The trace monomial of the transposition (0 2) is tr(WY)·tr(X)·tr(Z). -/
theorem traceMonomial₄_c02 (W X Y Z : M) :
    traceMonomial (c[0, 2] : Equiv.Perm (Fin 4)) ![W, X, Y, Z]
      = (W * Y).trace * X.trace * Z.trace := by
  calc traceMonomial (c[0, 2] : Equiv.Perm (Fin 4)) ![W, X, Y, Z]
      = ∑ a, ∑ b, ∑ c, ∑ d, W a c * X b b * Y c a * Z d d :=
        traceMonomial_four_eq _ W X Y Z 2 1 0 3
          (by decide) (by decide) (by decide) (by decide)
    _ = ∑ a, ∑ c, ∑ b, ∑ d, W a c * X b b * Y c a * Z d d :=
        sum4_swap12 fun a b c d => W a c * X b b * Y c a * Z d d
    _ = ∑ a, ∑ c, ∑ b, ∑ d, W a c * Y c a * X b b * Z d d :=
        sum4_congr fun a c b d => by ring
    _ = (∑ a, ∑ c, W a c * Y c a) * (∑ b, X b b) * ∑ d, Z d d :=
        sum4_factor_211
          (fun a c => W a c * Y c a)
          (fun b => X b b)
          (fun d => Z d d)
    _ = (W * Y).trace * X.trace * Z.trace := by
        rw [trace_sum₂ W Y, trace_sum₁ X, trace_sum₁ Z]

omit [CharZero K] in
/-- The trace monomial of the transposition (0 3) is tr(WZ)·tr(X)·tr(Y). -/
theorem traceMonomial₄_c03 (W X Y Z : M) :
    traceMonomial (c[0, 3] : Equiv.Perm (Fin 4)) ![W, X, Y, Z]
      = (W * Z).trace * X.trace * Y.trace := by
  calc traceMonomial (c[0, 3] : Equiv.Perm (Fin 4)) ![W, X, Y, Z]
      = ∑ a, ∑ b, ∑ c, ∑ d, W a d * X b b * Y c c * Z d a :=
        traceMonomial_four_eq _ W X Y Z 3 1 2 0
          (by decide) (by decide) (by decide) (by decide)
    _ = ∑ a, ∑ b, ∑ d, ∑ c, W a d * X b b * Y c c * Z d a :=
        sum4_swap23 fun a b c d => W a d * X b b * Y c c * Z d a
    _ = ∑ a, ∑ d, ∑ b, ∑ c, W a d * X b b * Y c c * Z d a :=
        sum4_swap12 fun a b d c => W a d * X b b * Y c c * Z d a
    _ = ∑ a, ∑ d, ∑ b, ∑ c, W a d * Z d a * X b b * Y c c :=
        sum4_congr fun a d b c => by ring
    _ = (∑ a, ∑ d, W a d * Z d a) * (∑ b, X b b) * ∑ c, Y c c :=
        sum4_factor_211
          (fun a d => W a d * Z d a)
          (fun b => X b b)
          (fun c => Y c c)
    _ = (W * Z).trace * X.trace * Y.trace := by
        rw [trace_sum₂ W Z, trace_sum₁ X, trace_sum₁ Y]

omit [CharZero K] in
/-- The trace monomial of the transposition (1 2) is tr(XY)·tr(W)·tr(Z). -/
theorem traceMonomial₄_c12 (W X Y Z : M) :
    traceMonomial (c[1, 2] : Equiv.Perm (Fin 4)) ![W, X, Y, Z]
      = (X * Y).trace * W.trace * Z.trace := by
  calc traceMonomial (c[1, 2] : Equiv.Perm (Fin 4)) ![W, X, Y, Z]
      = ∑ a, ∑ b, ∑ c, ∑ d, W a a * X b c * Y c b * Z d d :=
        traceMonomial_four_eq _ W X Y Z 0 2 1 3
          (by decide) (by decide) (by decide) (by decide)
    _ = ∑ b, ∑ a, ∑ c, ∑ d, W a a * X b c * Y c b * Z d d :=
        sum4_swap01 fun a b c d => W a a * X b c * Y c b * Z d d
    _ = ∑ b, ∑ c, ∑ a, ∑ d, W a a * X b c * Y c b * Z d d :=
        sum4_swap12 fun b a c d => W a a * X b c * Y c b * Z d d
    _ = ∑ b, ∑ c, ∑ a, ∑ d, X b c * Y c b * W a a * Z d d :=
        sum4_congr fun b c a d => by ring
    _ = (∑ b, ∑ c, X b c * Y c b) * (∑ a, W a a) * ∑ d, Z d d :=
        sum4_factor_211
          (fun b c => X b c * Y c b)
          (fun a => W a a)
          (fun d => Z d d)
    _ = (X * Y).trace * W.trace * Z.trace := by
        rw [trace_sum₂ X Y, trace_sum₁ W, trace_sum₁ Z]

omit [CharZero K] in
/-- The trace monomial of the transposition (1 3) is tr(XZ)·tr(W)·tr(Y). -/
theorem traceMonomial₄_c13 (W X Y Z : M) :
    traceMonomial (c[1, 3] : Equiv.Perm (Fin 4)) ![W, X, Y, Z]
      = (X * Z).trace * W.trace * Y.trace := by
  calc traceMonomial (c[1, 3] : Equiv.Perm (Fin 4)) ![W, X, Y, Z]
      = ∑ a, ∑ b, ∑ c, ∑ d, W a a * X b d * Y c c * Z d b :=
        traceMonomial_four_eq _ W X Y Z 0 3 2 1
          (by decide) (by decide) (by decide) (by decide)
    _ = ∑ b, ∑ a, ∑ c, ∑ d, W a a * X b d * Y c c * Z d b :=
        sum4_swap01 fun a b c d => W a a * X b d * Y c c * Z d b
    _ = ∑ b, ∑ a, ∑ d, ∑ c, W a a * X b d * Y c c * Z d b :=
        sum4_swap23 fun b a c d => W a a * X b d * Y c c * Z d b
    _ = ∑ b, ∑ d, ∑ a, ∑ c, W a a * X b d * Y c c * Z d b :=
        sum4_swap12 fun b a d c => W a a * X b d * Y c c * Z d b
    _ = ∑ b, ∑ d, ∑ a, ∑ c, X b d * Z d b * W a a * Y c c :=
        sum4_congr fun b d a c => by ring
    _ = (∑ b, ∑ d, X b d * Z d b) * (∑ a, W a a) * ∑ c, Y c c :=
        sum4_factor_211
          (fun b d => X b d * Z d b)
          (fun a => W a a)
          (fun c => Y c c)
    _ = (X * Z).trace * W.trace * Y.trace := by
        rw [trace_sum₂ X Z, trace_sum₁ W, trace_sum₁ Y]

omit [CharZero K] in
/-- The trace monomial of the transposition (2 3) is tr(YZ)·tr(W)·tr(X). -/
theorem traceMonomial₄_c23 (W X Y Z : M) :
    traceMonomial (c[2, 3] : Equiv.Perm (Fin 4)) ![W, X, Y, Z]
      = (Y * Z).trace * W.trace * X.trace := by
  calc traceMonomial (c[2, 3] : Equiv.Perm (Fin 4)) ![W, X, Y, Z]
      = ∑ a, ∑ b, ∑ c, ∑ d, W a a * X b b * Y c d * Z d c :=
        traceMonomial_four_eq _ W X Y Z 0 1 3 2
          (by decide) (by decide) (by decide) (by decide)
    _ = ∑ a, ∑ c, ∑ b, ∑ d, W a a * X b b * Y c d * Z d c :=
        sum4_swap12 fun a b c d => W a a * X b b * Y c d * Z d c
    _ = ∑ c, ∑ a, ∑ b, ∑ d, W a a * X b b * Y c d * Z d c :=
        sum4_swap01 fun a c b d => W a a * X b b * Y c d * Z d c
    _ = ∑ c, ∑ a, ∑ d, ∑ b, W a a * X b b * Y c d * Z d c :=
        sum4_swap23 fun c a b d => W a a * X b b * Y c d * Z d c
    _ = ∑ c, ∑ d, ∑ a, ∑ b, W a a * X b b * Y c d * Z d c :=
        sum4_swap12 fun c a d b => W a a * X b b * Y c d * Z d c
    _ = ∑ c, ∑ d, ∑ a, ∑ b, Y c d * Z d c * W a a * X b b :=
        sum4_congr fun c d a b => by ring
    _ = (∑ c, ∑ d, Y c d * Z d c) * (∑ a, W a a) * ∑ b, X b b :=
        sum4_factor_211
          (fun c d => Y c d * Z d c)
          (fun a => W a a)
          (fun b => X b b)
    _ = (Y * Z).trace * W.trace * X.trace := by
        rw [trace_sum₂ Y Z, trace_sum₁ W, trace_sum₁ X]

omit [CharZero K] in
/-- The trace monomial of the identity is tr(W)·tr(X)·tr(Y)·tr(Z). -/
theorem traceMonomial₄_one (W X Y Z : M) :
    traceMonomial (1 : Equiv.Perm (Fin 4)) ![W, X, Y, Z]
      = W.trace * X.trace * Y.trace * Z.trace := by
  calc traceMonomial (1 : Equiv.Perm (Fin 4)) ![W, X, Y, Z]
      = ∑ a, ∑ b, ∑ c, ∑ d, W a a * X b b * Y c c * Z d d :=
        traceMonomial_four_eq _ W X Y Z 0 1 2 3
          (by decide) (by decide) (by decide) (by decide)
    _ = (∑ a, W a a) * (∑ b, X b b) * (∑ c, Y c c) * ∑ d, Z d d :=
        sum4_factor_1111
          (fun a => W a a)
          (fun b => X b b)
          (fun c => Y c c)
          (fun d => Z d d)
    _ = W.trace * X.trace * Y.trace * Z.trace := by
        rw [trace_sum₁ W, trace_sum₁ X, trace_sum₁ Y, trace_sum₁ Z]

/-! ## The classification at order four -/

/-- A curried 4-linear form on Mₙ(K), as a multilinear map on families indexed by `Fin 4`. -/
def ofCurried₄ (T : M →ₗ[K] M →ₗ[K] M →ₗ[K] M →ₗ[K] K) :
    MultilinearMap K (fun _ : Fin 4 => M) K where
  toFun X := T (X 0) (X 1) (X 2) (X 3)
  map_update_add' := by
    intro inst X m x y
    obtain rfl : inst = instDecidableEqFin 4 := Subsingleton.elim _ _
    fin_cases m <;> simp
  map_update_smul' := by
    intro inst X m c x
    obtain rfl : inst = instDecidableEqFin 4 := Subsingleton.elim _ _
    fin_cases m <;> simp

omit [CharZero K] in
/-- The value of `ofCurried₄ T` on a family is T applied to its four members. -/
lemma ofCurried₄_apply (T : M →ₗ[K] M →ₗ[K] M →ₗ[K] M →ₗ[K] K) (X : Fin 4 → M) :
    ofCurried₄ T X = T (X 0) (X 1) (X 2) (X 3) := rfl

omit [CharZero K] in
/-- The four-term infinitesimal invariance of a curried 4-linear form is the invariance of the
associated multilinear map. -/
lemma ofCurried₄_isInvariant (T : M →ₗ[K] M →ₗ[K] M →ₗ[K] M →ₗ[K] K)
    (hT : ∀ A W X Y Z : M, T (A * W - W * A) X Y Z + T W (A * X - X * A) Y Z
      + T W X (A * Y - Y * A) Z + T W X Y (A * Z - Z * A) = 0) :
    IsInvariant (ofCurried₄ T) := by
  intro A X
  rw [Fin.sum_univ_four]
  exact hT A (X 0) (X 1) (X 2) (X 3)

/-- **The classification at order four.** For n ≥ 4 (characteristic zero), a 4-linear form on
Mₙ(K) invariant under every matching is a linear combination of the 24 trace monomials, one for
each permutation of the four slots. The lemmas `traceMonomial₄_…` identify each of the 24 with a
product of traces of words, and `invariant_quadrilinear_classification_explicit` restates this
theorem with the 24 terms written out. -/
theorem invariant_quadrilinear_classification (hn : 4 ≤ n)
    (T : M →ₗ[K] M →ₗ[K] M →ₗ[K] M →ₗ[K] K)
    (hT : ∀ A W X Y Z : M, T (A * W - W * A) X Y Z + T W (A * X - X * A) Y Z
      + T W X (A * Y - Y * A) Z + T W X Y (A * Z - Z * A) = 0) :
    ∃ c : Equiv.Perm (Fin 4) → K, ∀ W X Y Z : M,
      T W X Y Z = ∑ σ, c σ * traceMonomial σ ![W, X, Y, Z] := by
  obtain ⟨c, hc⟩ := invariant_multilinear_classification hn (ofCurried₄ T)
    (ofCurried₄_isInvariant T hT)
  refine ⟨c, fun W X Y Z => ?_⟩
  calc T W X Y Z = ofCurried₄ T ![W, X, Y, Z] := rfl
    _ = (∑ σ, c σ • traceMonomial σ : MultilinearMap K (fun _ : Fin 4 => M) K)
          ![W, X, Y, Z] := by rw [← hc]
    _ = ∑ σ, c σ * traceMonomial σ ![W, X, Y, Z] := by
        simp only [MultilinearMap.sum_apply, MultilinearMap.smul_apply, smul_eq_mul]

omit [CharZero K] in
/-- **Independence at order four.** For n ≥ 4 a combination of the 24 trace monomials that
vanishes on all quadruples of matrices has all coefficients zero. So the coefficients in the
classification are unique. -/
theorem quadrilinear_trace_monomials_independent (hn : 4 ≤ n) (c : Equiv.Perm (Fin 4) → K)
    (h : ∀ W X Y Z : M, ∑ σ, c σ * traceMonomial σ ![W, X, Y, Z] = 0) : ∀ σ, c σ = 0 := by
  refine Fintype.linearIndependent_iff.mp (traceMonomial_independent (K := K) hn) c ?_
  refine MultilinearMap.ext fun X => ?_
  have hX : X = ![X 0, X 1, X 2, X 3] := by
    funext m
    fin_cases m <;> rfl
  rw [hX]
  simpa only [MultilinearMap.sum_apply, MultilinearMap.smul_apply, smul_eq_mul,
    MultilinearMap.zero_apply] using h (X 0) (X 1) (X 2) (X 3)

/-! ## The order-four classification with the 24 terms written out -/

/-- The 24 permutations of four slots in the order used by the explicit statements: the six
4-cycles, the eight 3-cycles, the three double transpositions, the six transpositions, and the
identity. -/
def perms₄ : List (Equiv.Perm (Fin 4)) :=
  [c[0, 1, 2, 3], c[0, 1, 3, 2], c[0, 2, 1, 3], c[0, 2, 3, 1], c[0, 3, 1, 2], c[0, 3, 2, 1],
   c[0, 1, 2], c[0, 2, 1], c[0, 1, 3], c[0, 3, 1], c[0, 2, 3], c[0, 3, 2], c[1, 2, 3], c[1, 3, 2],
   c[0, 1] * c[2, 3], c[0, 2] * c[1, 3], c[0, 3] * c[1, 2], c[0, 1], c[0, 2], c[0, 3], c[1, 2],
   c[1, 3], c[2, 3], 1]

/-- The 24 listed permutations are distinct. -/
lemma perms₄_nodup : perms₄.Nodup := by decide

/-- Every permutation of four slots occurs in the list `perms₄`. -/
lemma mem_perms₄ (σ : Equiv.Perm (Fin 4)) : σ ∈ perms₄ := by
  have hcard : perms₄.toFinset.card = Fintype.card (Equiv.Perm (Fin 4)) := by
    rw [List.toFinset_card_of_nodup perms₄_nodup, Fintype.card_perm, Fintype.card_fin]
    rfl
  have h := Finset.eq_univ_of_card _ hcard
  exact List.mem_toFinset.mp (h ▸ Finset.mem_univ σ)

/-- The list `perms₄` as an enumeration of the permutations of four slots by `Fin 24`. -/
def perms₄Equiv : Fin 24 ≃ Equiv.Perm (Fin 4) :=
  perms₄_nodup.getEquivOfForallMemList perms₄ mem_perms₄

omit [CharZero K] in
/-- A combination of the 24 trace monomials, indexed through `perms₄Equiv`, written out as 24
products of traces of words. -/
lemma sum_perms₄_explicit (c : Fin 24 → K) (W X Y Z : M) :
    ∑ i, c i * traceMonomial (perms₄Equiv i) ![W, X, Y, Z]
      =
        c 0 * (W * X * Y * Z).trace
      + c 1 * (W * X * Z * Y).trace
      + c 2 * (W * Y * X * Z).trace
      + c 3 * (W * Y * Z * X).trace
      + c 4 * (W * Z * X * Y).trace
      + c 5 * (W * Z * Y * X).trace
      + c 6 * ((W * X * Y).trace * Z.trace)
      + c 7 * ((W * Y * X).trace * Z.trace)
      + c 8 * ((W * X * Z).trace * Y.trace)
      + c 9 * ((W * Z * X).trace * Y.trace)
      + c 10 * ((W * Y * Z).trace * X.trace)
      + c 11 * ((W * Z * Y).trace * X.trace)
      + c 12 * ((X * Y * Z).trace * W.trace)
      + c 13 * ((X * Z * Y).trace * W.trace)
      + c 14 * ((W * X).trace * (Y * Z).trace)
      + c 15 * ((W * Y).trace * (X * Z).trace)
      + c 16 * ((W * Z).trace * (X * Y).trace)
      + c 17 * ((W * X).trace * Y.trace * Z.trace)
      + c 18 * ((W * Y).trace * X.trace * Z.trace)
      + c 19 * ((W * Z).trace * X.trace * Y.trace)
      + c 20 * ((X * Y).trace * W.trace * Z.trace)
      + c 21 * ((X * Z).trace * W.trace * Y.trace)
      + c 22 * ((Y * Z).trace * W.trace * X.trace)
      + c 23 * (W.trace * X.trace * Y.trace * Z.trace) := by
  have h0 : traceMonomial (perms₄Equiv 0) ![W, X, Y, Z]
      = (W * X * Y * Z).trace := traceMonomial₄_c0123 W X Y Z
  have h1 : traceMonomial (perms₄Equiv 1) ![W, X, Y, Z]
      = (W * X * Z * Y).trace := traceMonomial₄_c0132 W X Y Z
  have h2 : traceMonomial (perms₄Equiv 2) ![W, X, Y, Z]
      = (W * Y * X * Z).trace := traceMonomial₄_c0213 W X Y Z
  have h3 : traceMonomial (perms₄Equiv 3) ![W, X, Y, Z]
      = (W * Y * Z * X).trace := traceMonomial₄_c0231 W X Y Z
  have h4 : traceMonomial (perms₄Equiv 4) ![W, X, Y, Z]
      = (W * Z * X * Y).trace := traceMonomial₄_c0312 W X Y Z
  have h5 : traceMonomial (perms₄Equiv 5) ![W, X, Y, Z]
      = (W * Z * Y * X).trace := traceMonomial₄_c0321 W X Y Z
  have h6 : traceMonomial (perms₄Equiv 6) ![W, X, Y, Z]
      = (W * X * Y).trace * Z.trace := traceMonomial₄_c012 W X Y Z
  have h7 : traceMonomial (perms₄Equiv 7) ![W, X, Y, Z]
      = (W * Y * X).trace * Z.trace := traceMonomial₄_c021 W X Y Z
  have h8 : traceMonomial (perms₄Equiv 8) ![W, X, Y, Z]
      = (W * X * Z).trace * Y.trace := traceMonomial₄_c013 W X Y Z
  have h9 : traceMonomial (perms₄Equiv 9) ![W, X, Y, Z]
      = (W * Z * X).trace * Y.trace := traceMonomial₄_c031 W X Y Z
  have h10 : traceMonomial (perms₄Equiv 10) ![W, X, Y, Z]
      = (W * Y * Z).trace * X.trace := traceMonomial₄_c023 W X Y Z
  have h11 : traceMonomial (perms₄Equiv 11) ![W, X, Y, Z]
      = (W * Z * Y).trace * X.trace := traceMonomial₄_c032 W X Y Z
  have h12 : traceMonomial (perms₄Equiv 12) ![W, X, Y, Z]
      = (X * Y * Z).trace * W.trace := traceMonomial₄_c123 W X Y Z
  have h13 : traceMonomial (perms₄Equiv 13) ![W, X, Y, Z]
      = (X * Z * Y).trace * W.trace := traceMonomial₄_c132 W X Y Z
  have h14 : traceMonomial (perms₄Equiv 14) ![W, X, Y, Z]
      = (W * X).trace * (Y * Z).trace := traceMonomial₄_c01_c23 W X Y Z
  have h15 : traceMonomial (perms₄Equiv 15) ![W, X, Y, Z]
      = (W * Y).trace * (X * Z).trace := traceMonomial₄_c02_c13 W X Y Z
  have h16 : traceMonomial (perms₄Equiv 16) ![W, X, Y, Z]
      = (W * Z).trace * (X * Y).trace := traceMonomial₄_c03_c12 W X Y Z
  have h17 : traceMonomial (perms₄Equiv 17) ![W, X, Y, Z]
      = (W * X).trace * Y.trace * Z.trace := traceMonomial₄_c01 W X Y Z
  have h18 : traceMonomial (perms₄Equiv 18) ![W, X, Y, Z]
      = (W * Y).trace * X.trace * Z.trace := traceMonomial₄_c02 W X Y Z
  have h19 : traceMonomial (perms₄Equiv 19) ![W, X, Y, Z]
      = (W * Z).trace * X.trace * Y.trace := traceMonomial₄_c03 W X Y Z
  have h20 : traceMonomial (perms₄Equiv 20) ![W, X, Y, Z]
      = (X * Y).trace * W.trace * Z.trace := traceMonomial₄_c12 W X Y Z
  have h21 : traceMonomial (perms₄Equiv 21) ![W, X, Y, Z]
      = (X * Z).trace * W.trace * Y.trace := traceMonomial₄_c13 W X Y Z
  have h22 : traceMonomial (perms₄Equiv 22) ![W, X, Y, Z]
      = (Y * Z).trace * W.trace * X.trace := traceMonomial₄_c23 W X Y Z
  have h23 : traceMonomial (perms₄Equiv 23) ![W, X, Y, Z]
      = W.trace * X.trace * Y.trace * Z.trace := traceMonomial₄_one W X Y Z
  simp only [Fin.sum_univ_ofNat]
  rw [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20,
    h21, h22, h23]

/-- **The classification at order four, written out.** For n ≥ 4 (characteristic zero), a
4-linear form on Mₙ(K) invariant under every matching is a linear combination of the 24 products
of traces of words in W, X, Y, Z in which each letter occurs once: six of the shape tr(····),
eight of the shape tr(···)·tr(·), three of the shape tr(··)·tr(··), six of the shape
tr(··)·tr(·)·tr(·), and tr(W)·tr(X)·tr(Y)·tr(Z). -/
theorem invariant_quadrilinear_classification_explicit (hn : 4 ≤ n)
    (T : M →ₗ[K] M →ₗ[K] M →ₗ[K] M →ₗ[K] K)
    (hT : ∀ A W X Y Z : M, T (A * W - W * A) X Y Z + T W (A * X - X * A) Y Z
      + T W X (A * Y - Y * A) Z + T W X Y (A * Z - Z * A) = 0) :
    ∃ c : Fin 24 → K, ∀ W X Y Z : M, T W X Y Z
      =
        c 0 * (W * X * Y * Z).trace
      + c 1 * (W * X * Z * Y).trace
      + c 2 * (W * Y * X * Z).trace
      + c 3 * (W * Y * Z * X).trace
      + c 4 * (W * Z * X * Y).trace
      + c 5 * (W * Z * Y * X).trace
      + c 6 * ((W * X * Y).trace * Z.trace)
      + c 7 * ((W * Y * X).trace * Z.trace)
      + c 8 * ((W * X * Z).trace * Y.trace)
      + c 9 * ((W * Z * X).trace * Y.trace)
      + c 10 * ((W * Y * Z).trace * X.trace)
      + c 11 * ((W * Z * Y).trace * X.trace)
      + c 12 * ((X * Y * Z).trace * W.trace)
      + c 13 * ((X * Z * Y).trace * W.trace)
      + c 14 * ((W * X).trace * (Y * Z).trace)
      + c 15 * ((W * Y).trace * (X * Z).trace)
      + c 16 * ((W * Z).trace * (X * Y).trace)
      + c 17 * ((W * X).trace * Y.trace * Z.trace)
      + c 18 * ((W * Y).trace * X.trace * Z.trace)
      + c 19 * ((W * Z).trace * X.trace * Y.trace)
      + c 20 * ((X * Y).trace * W.trace * Z.trace)
      + c 21 * ((X * Z).trace * W.trace * Y.trace)
      + c 22 * ((Y * Z).trace * W.trace * X.trace)
      + c 23 * (W.trace * X.trace * Y.trace * Z.trace) := by
  obtain ⟨c, hc⟩ := invariant_quadrilinear_classification hn T hT
  refine ⟨fun i => c (perms₄Equiv i), fun W X Y Z => ?_⟩
  rw [hc W X Y Z, ← Equiv.sum_comp perms₄Equiv]
  exact sum_perms₄_explicit (fun i => c (perms₄Equiv i)) W X Y Z

omit [CharZero K] in
/-- **Independence at order four, written out.** For n ≥ 4, if a combination of the 24 products
of traces of words vanishes on all quadruples of matrices, then all 24 coefficients are zero. -/
theorem quadrilinear_trace_monomials_independent_explicit (hn : 4 ≤ n) (c : Fin 24 → K)
    (h : ∀ W X Y Z : M,
        c 0 * (W * X * Y * Z).trace
      + c 1 * (W * X * Z * Y).trace
      + c 2 * (W * Y * X * Z).trace
      + c 3 * (W * Y * Z * X).trace
      + c 4 * (W * Z * X * Y).trace
      + c 5 * (W * Z * Y * X).trace
      + c 6 * ((W * X * Y).trace * Z.trace)
      + c 7 * ((W * Y * X).trace * Z.trace)
      + c 8 * ((W * X * Z).trace * Y.trace)
      + c 9 * ((W * Z * X).trace * Y.trace)
      + c 10 * ((W * Y * Z).trace * X.trace)
      + c 11 * ((W * Z * Y).trace * X.trace)
      + c 12 * ((X * Y * Z).trace * W.trace)
      + c 13 * ((X * Z * Y).trace * W.trace)
      + c 14 * ((W * X).trace * (Y * Z).trace)
      + c 15 * ((W * Y).trace * (X * Z).trace)
      + c 16 * ((W * Z).trace * (X * Y).trace)
      + c 17 * ((W * X).trace * Y.trace * Z.trace)
      + c 18 * ((W * Y).trace * X.trace * Z.trace)
      + c 19 * ((W * Z).trace * X.trace * Y.trace)
      + c 20 * ((X * Y).trace * W.trace * Z.trace)
      + c 21 * ((X * Z).trace * W.trace * Y.trace)
      + c 22 * ((Y * Z).trace * W.trace * X.trace)
      + c 23 * (W.trace * X.trace * Y.trace * Z.trace) = 0) :
    ∀ i, c i = 0 := by
  have hg : ∀ σ, c (perms₄Equiv.symm σ) = 0 :=
    quadrilinear_trace_monomials_independent hn (fun σ => c (perms₄Equiv.symm σ))
      fun W X Y Z => by
        rw [← Equiv.sum_comp perms₄Equiv]
        simp only [Equiv.symm_apply_apply]
        rw [sum_perms₄_explicit]
        exact h W X Y Z
  intro i
  simpa only [Equiv.symm_apply_apply] using hg (perms₄Equiv i)

/-! ## Why n ≥ 4: the relation at n = 3 -/

omit [CharZero K] in
/-- **The bound n ≥ 4 cannot be lowered for independence.** On 3 × 3 matrices the 24 products of
traces of words satisfy a linear relation with all coefficients ±1: the signed sum over the 24
permutations of four slots vanishes. -/
theorem trace_monomials_dependent_three (W X Y Z : Matrix (Fin 3) (Fin 3) K) :
    - (W * X * Y * Z).trace - (W * X * Z * Y).trace - (W * Y * X * Z).trace
      - (W * Y * Z * X).trace - (W * Z * X * Y).trace - (W * Z * Y * X).trace
      + (W * X * Y).trace * Z.trace + (W * Y * X).trace * Z.trace
      + (W * X * Z).trace * Y.trace + (W * Z * X).trace * Y.trace
      + (W * Y * Z).trace * X.trace + (W * Z * Y).trace * X.trace
      + (X * Y * Z).trace * W.trace + (X * Z * Y).trace * W.trace
      + (W * X).trace * (Y * Z).trace + (W * Y).trace * (X * Z).trace
      + (W * Z).trace * (X * Y).trace
      - (W * X).trace * Y.trace * Z.trace - (W * Y).trace * X.trace * Z.trace
      - (W * Z).trace * X.trace * Y.trace - (X * Y).trace * W.trace * Z.trace
      - (X * Z).trace * W.trace * Y.trace - (Y * Z).trace * W.trace * X.trace
      + W.trace * X.trace * Y.trace * Z.trace = 0 := by
  simp only [trace, diag_apply, mul_apply, Fin.sum_univ_three]
  ring

/-! ## Check at order three: the statement of `L7DegreeThreeInvariants` from the general theorem

The six trace monomials at k = 3 are the six monomials of `L7DegreeThreeInvariants`, and the
general classification at k = 3 gives the statement of
`ChainTheory.Trilinear.invariant_trilinear_classification` again. -/

omit [CharZero K] in
/-- The trace monomial of the 3-cycle (0 1 2) is tr(XYZ). -/
theorem traceMonomial₃_c012 (X Y Z : M) :
    traceMonomial (c[0, 1, 2] : Equiv.Perm (Fin 3)) ![X, Y, Z]
      = (X * Y * Z).trace := by
  calc traceMonomial (c[0, 1, 2] : Equiv.Perm (Fin 3)) ![X, Y, Z]
      = ∑ a, ∑ b, ∑ c, X a b * Y b c * Z c a :=
        traceMonomial_three_eq _ X Y Z 1 2 0
          (by decide) (by decide) (by decide)
    _ = (X * Y * Z).trace :=
        (trace_sum₃ X Y Z).symm

omit [CharZero K] in
/-- The trace monomial of the 3-cycle (0 2 1) is tr(XZY). -/
theorem traceMonomial₃_c021 (X Y Z : M) :
    traceMonomial (c[0, 2, 1] : Equiv.Perm (Fin 3)) ![X, Y, Z]
      = (X * Z * Y).trace := by
  calc traceMonomial (c[0, 2, 1] : Equiv.Perm (Fin 3)) ![X, Y, Z]
      = ∑ a, ∑ b, ∑ c, X a c * Y b a * Z c b :=
        traceMonomial_three_eq _ X Y Z 2 0 1
          (by decide) (by decide) (by decide)
    _ = ∑ a, ∑ c, ∑ b, X a c * Y b a * Z c b :=
        sum3_swap12 fun a b c => X a c * Y b a * Z c b
    _ = ∑ a, ∑ c, ∑ b, X a c * Z c b * Y b a :=
        sum3_congr fun a c b => by ring
    _ = (X * Z * Y).trace :=
        (trace_sum₃ X Z Y).symm

omit [CharZero K] in
/-- The trace monomial of the transposition (0 1) is tr(XY)·tr(Z). -/
theorem traceMonomial₃_c01 (X Y Z : M) :
    traceMonomial (c[0, 1] : Equiv.Perm (Fin 3)) ![X, Y, Z]
      = (X * Y).trace * Z.trace := by
  calc traceMonomial (c[0, 1] : Equiv.Perm (Fin 3)) ![X, Y, Z]
      = ∑ a, ∑ b, ∑ c, X a b * Y b a * Z c c :=
        traceMonomial_three_eq _ X Y Z 1 0 2
          (by decide) (by decide) (by decide)
    _ = (∑ a, ∑ b, X a b * Y b a) * ∑ c, Z c c :=
        sum3_factor_21
          (fun a b => X a b * Y b a)
          (fun c => Z c c)
    _ = (X * Y).trace * Z.trace := by
        rw [trace_sum₂ X Y, trace_sum₁ Z]

omit [CharZero K] in
/-- The trace monomial of the transposition (0 2) is tr(XZ)·tr(Y). -/
theorem traceMonomial₃_c02 (X Y Z : M) :
    traceMonomial (c[0, 2] : Equiv.Perm (Fin 3)) ![X, Y, Z]
      = (X * Z).trace * Y.trace := by
  calc traceMonomial (c[0, 2] : Equiv.Perm (Fin 3)) ![X, Y, Z]
      = ∑ a, ∑ b, ∑ c, X a c * Y b b * Z c a :=
        traceMonomial_three_eq _ X Y Z 2 1 0
          (by decide) (by decide) (by decide)
    _ = ∑ a, ∑ c, ∑ b, X a c * Y b b * Z c a :=
        sum3_swap12 fun a b c => X a c * Y b b * Z c a
    _ = ∑ a, ∑ c, ∑ b, X a c * Z c a * Y b b :=
        sum3_congr fun a c b => by ring
    _ = (∑ a, ∑ c, X a c * Z c a) * ∑ b, Y b b :=
        sum3_factor_21
          (fun a c => X a c * Z c a)
          (fun b => Y b b)
    _ = (X * Z).trace * Y.trace := by
        rw [trace_sum₂ X Z, trace_sum₁ Y]

omit [CharZero K] in
/-- The trace monomial of the transposition (1 2) is tr(YZ)·tr(X). -/
theorem traceMonomial₃_c12 (X Y Z : M) :
    traceMonomial (c[1, 2] : Equiv.Perm (Fin 3)) ![X, Y, Z]
      = (Y * Z).trace * X.trace := by
  calc traceMonomial (c[1, 2] : Equiv.Perm (Fin 3)) ![X, Y, Z]
      = ∑ a, ∑ b, ∑ c, X a a * Y b c * Z c b :=
        traceMonomial_three_eq _ X Y Z 0 2 1
          (by decide) (by decide) (by decide)
    _ = ∑ b, ∑ a, ∑ c, X a a * Y b c * Z c b :=
        sum3_swap01 fun a b c => X a a * Y b c * Z c b
    _ = ∑ b, ∑ c, ∑ a, X a a * Y b c * Z c b :=
        sum3_swap12 fun b a c => X a a * Y b c * Z c b
    _ = ∑ b, ∑ c, ∑ a, Y b c * Z c b * X a a :=
        sum3_congr fun b c a => by ring
    _ = (∑ b, ∑ c, Y b c * Z c b) * ∑ a, X a a :=
        sum3_factor_21
          (fun b c => Y b c * Z c b)
          (fun a => X a a)
    _ = (Y * Z).trace * X.trace := by
        rw [trace_sum₂ Y Z, trace_sum₁ X]

omit [CharZero K] in
/-- The trace monomial of the identity is tr(X)·tr(Y)·tr(Z). -/
theorem traceMonomial₃_one (X Y Z : M) :
    traceMonomial (1 : Equiv.Perm (Fin 3)) ![X, Y, Z]
      = X.trace * Y.trace * Z.trace := by
  calc traceMonomial (1 : Equiv.Perm (Fin 3)) ![X, Y, Z]
      = ∑ a, ∑ b, ∑ c, X a a * Y b b * Z c c :=
        traceMonomial_three_eq _ X Y Z 0 1 2
          (by decide) (by decide) (by decide)
    _ = (∑ a, X a a) * (∑ b, Y b b) * ∑ c, Z c c :=
        sum3_factor_111
          (fun a => X a a)
          (fun b => Y b b)
          (fun c => Z c c)
    _ = X.trace * Y.trace * Z.trace := by
        rw [trace_sum₁ X, trace_sum₁ Y, trace_sum₁ Z]

/-- A curried trilinear form on Mₙ(K), as a multilinear map on families indexed by `Fin 3`. -/
def ofCurried₃ (T : M →ₗ[K] M →ₗ[K] M →ₗ[K] K) :
    MultilinearMap K (fun _ : Fin 3 => M) K where
  toFun X := T (X 0) (X 1) (X 2)
  map_update_add' := by
    intro inst X m x y
    obtain rfl : inst = instDecidableEqFin 3 := Subsingleton.elim _ _
    fin_cases m <;> simp
  map_update_smul' := by
    intro inst X m c x
    obtain rfl : inst = instDecidableEqFin 3 := Subsingleton.elim _ _
    fin_cases m <;> simp

omit [CharZero K] in
/-- The value of `ofCurried₃ T` on a family is T applied to its three members. -/
lemma ofCurried₃_apply (T : M →ₗ[K] M →ₗ[K] M →ₗ[K] K) (X : Fin 3 → M) :
    ofCurried₃ T X = T (X 0) (X 1) (X 2) := rfl

omit [CharZero K] in
/-- Invariance in the sense of `L7DegreeThreeInvariants` is the invariance of the associated
multilinear map. -/
lemma ofCurried₃_isInvariant (T : M →ₗ[K] M →ₗ[K] M →ₗ[K] K) (hT : Trilinear.IsInvariant T) :
    IsInvariant (ofCurried₃ T) := by
  intro A X
  rw [Fin.sum_univ_three]
  exact hT A (X 0) (X 1) (X 2)

/-- The six permutations of three slots, in the order of the six monomials of
`L7DegreeThreeInvariants`. -/
def perms₃ : List (Equiv.Perm (Fin 3)) :=
  [c[0, 1, 2], c[0, 2, 1], c[0, 1], c[0, 2], c[1, 2], 1]

/-- The six listed permutations are distinct. -/
lemma perms₃_nodup : perms₃.Nodup := by decide

/-- Every permutation of three slots occurs in the list `perms₃`. -/
lemma mem_perms₃ (σ : Equiv.Perm (Fin 3)) : σ ∈ perms₃ := by
  have hcard : perms₃.toFinset.card = Fintype.card (Equiv.Perm (Fin 3)) := by
    rw [List.toFinset_card_of_nodup perms₃_nodup, Fintype.card_perm, Fintype.card_fin]
    rfl
  have h := Finset.eq_univ_of_card _ hcard
  exact List.mem_toFinset.mp (h ▸ Finset.mem_univ σ)

/-- The list `perms₃` as an enumeration of the permutations of three slots by `Fin 6`. -/
def perms₃Equiv : Fin 6 ≃ Equiv.Perm (Fin 3) :=
  perms₃_nodup.getEquivOfForallMemList perms₃ mem_perms₃

/-- **Order three from the general theorem.** The classification at k = 3, written out, is the
statement of `ChainTheory.Trilinear.invariant_trilinear_classification`: for n ≥ 3
(characteristic zero) an invariant trilinear form is a combination of the six trace monomials. -/
theorem invariant_trilinear_classification_of_general (hn : 3 ≤ n)
    (T : M →ₗ[K] M →ₗ[K] M →ₗ[K] K) (hT : Trilinear.IsInvariant T) :
    ∃ c₁ c₂ c₃ c₄ c₅ c₆ : K, ∀ X Y Z : M,
      T X Y Z = c₁ * (X * Y * Z).trace + c₂ * (X * Z * Y).trace
        + c₃ * ((X * Y).trace * Z.trace) + c₄ * ((X * Z).trace * Y.trace)
        + c₅ * ((Y * Z).trace * X.trace) + c₆ * (X.trace * Y.trace * Z.trace) := by
  obtain ⟨c, hc⟩ := invariant_multilinear_classification hn (ofCurried₃ T)
    (ofCurried₃_isInvariant T hT)
  refine ⟨c (perms₃Equiv 0), c (perms₃Equiv 1), c (perms₃Equiv 2), c (perms₃Equiv 3),
    c (perms₃Equiv 4), c (perms₃Equiv 5), fun X Y Z => ?_⟩
  have h0 : traceMonomial (perms₃Equiv 0) ![X, Y, Z] = (X * Y * Z).trace :=
    traceMonomial₃_c012 X Y Z
  have h1 : traceMonomial (perms₃Equiv 1) ![X, Y, Z] = (X * Z * Y).trace :=
    traceMonomial₃_c021 X Y Z
  have h2 : traceMonomial (perms₃Equiv 2) ![X, Y, Z] = (X * Y).trace * Z.trace :=
    traceMonomial₃_c01 X Y Z
  have h3 : traceMonomial (perms₃Equiv 3) ![X, Y, Z] = (X * Z).trace * Y.trace :=
    traceMonomial₃_c02 X Y Z
  have h4 : traceMonomial (perms₃Equiv 4) ![X, Y, Z] = (Y * Z).trace * X.trace :=
    traceMonomial₃_c12 X Y Z
  have h5 : traceMonomial (perms₃Equiv 5) ![X, Y, Z] = X.trace * Y.trace * Z.trace :=
    traceMonomial₃_one X Y Z
  calc T X Y Z = ofCurried₃ T ![X, Y, Z] := rfl
    _ = (∑ σ, c σ • traceMonomial σ : MultilinearMap K (fun _ : Fin 3 => M) K)
          ![X, Y, Z] := by rw [← hc]
    _ = ∑ σ, c σ * traceMonomial σ ![X, Y, Z] := by
        simp only [MultilinearMap.sum_apply, MultilinearMap.smul_apply, smul_eq_mul]
    _ = ∑ i, c (perms₃Equiv i) * traceMonomial (perms₃Equiv i) ![X, Y, Z] :=
        (Equiv.sum_comp perms₃Equiv _).symm
    _ = _ := by rw [Fin.sum_univ_six, h0, h1, h2, h3, h4, h5]

end ChainTheory.Multilinear
