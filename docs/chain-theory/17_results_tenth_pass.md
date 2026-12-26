# Results — tenth pass (interim): path D at the seed, and at every order up to n

**Date:** 26 December 2026. **Status: interim.** The pass has three parts. Part 1 (path D, Lean) is
complete and is reported here. Part 2 (path B) reached source reading only: its pre-registration
file is not yet written and no calculation was run. Part 3 (path F) was not started. The pass was
paused at that point and resumes from §7.
- Lean: `lean_verify/chain_theory/L7DegreeThreeAtTwo.lean` and
  `lean_verify/chain_theory/L7DegreeFourInvariants.lean`, both in the `ChainTheory` library, which
  builds whole (`lake build ChainTheory`, 8257 jobs).
- Every theorem named below depends only on `propext`, `Classical.choice` and `Quot.sound`
  (`#print axioms`, output in §6). No `sorry`, no `native_decide`.
- No grade changes.

## 1 · What was attempted

**The residue left by the ninth pass.** What every matching fixes was machine-checked at orders one
and two, and at order three for n ≥ 3. Two things stayed cited (the First Fundamental Theorem for
matrices; Procesi, Adv. Math. 19 (1976) 306):
- order three at n = 2, which is the Tree's seed M₂(ℂ);
- every order from four up.

**This pass.**
- Order three at n = 2, by the same matrix-unit method.
- Order four for n ≥ 4, by the same method. Writing 24 monomials out by hand does not scale, so the
  argument was carried out once for every order k, for n ≥ k. Order four is then the case k = 4.

## 2 · The theorems at the seed (Lean, `L7DegreeThreeAtTwo.lean`)

Throughout, "invariant" is the hypothesis of the ninth-pass file, unchanged:
T([A,X],Y,Z) + T(X,[A,Y],Z) + T(X,Y,[A,Z]) = 0 for all A, X, Y, Z.

**`invariant_trilinear_classification_two`.** In characteristic zero, an invariant trilinear form on
M₂(K) is a linear combination of the six trace monomials

> **tr(XYZ), tr(XZY), tr(XY)·tr(Z), tr(XZ)·tr(Y), tr(YZ)·tr(X), tr(X)·tr(Y)·tr(Z).**

At n = 2 the six satisfy one linear relation (ninth pass, `trace_monomials_dependent_two`), so the
sharper statements are:
- **`trace_monomials_span_five_two`**: the first five already span (characteristic zero).
  `trilinear_eq_five_monomials_two` gives the five coefficients explicitly, in terms of the values
  of the form on five triples of matrix units.
- **`trace_monomials_independent_five_two`**: those five are linearly independent (any field).
- **`finrank_invariant_trilinear_two`**: the space of invariant trilinear forms on M₂(K) has
  **dimension 5** (characteristic zero).

**`invariant_trilinear_classification_all`.** In characteristic zero, for **every n**, an invariant
trilinear form on Mₙ(K) is a linear combination of the six trace monomials. The cases are n = 0 and
n = 1 (trivial), n = 2 (this file) and n ≥ 3 (ninth pass).

**How the proof at n = 2 runs.** Write u for the values of the form on triples of matrix units.
1. The weight condition kills 44 of the 64 values; 20 remain.
2. **The vanishing lemma** (`eq_zero_of_reference_two`): an invariant form that vanishes on five
   reference triples vanishes everywhere. The other fifteen values are obtained one at a time from
   explicit instances of the relation for the matchings E₀₁ and E₁₀. The instances were found by a
   computer-algebra search; each is then checked by Lean.
3. On the five reference triples the first five monomials take the values of a triangular matrix
   with unit diagonal. Subtracting the matching combination from T leaves a form that step 2 kills.
4. For the dimension: evaluation on the five reference triples is a linear map to K⁵, injective by
   step 2 and surjective by step 3.

Characteristic zero is used only through 2 ≠ 0 and 3 ≠ 0.

## 3 · The theorems at every order k ≤ n (Lean, `L7DegreeFourInvariants.lean`)

**The trace monomials.** For a permutation σ of k slots, the trace monomial of σ is the k-linear
form (X₀, …, X_{k−1}) ↦ Σ over index families i of Π_m (X_m)_{i_m, i_{σ m}}. It is the product, over
the cycles of σ, of the trace of the word read along the cycle. That identification is proved in
Lean for every permutation at k = 3 (six lemmas) and at k = 4 (24 lemmas), and not for general k.

**`invariant_multilinear_classification`.** For every k ≤ n, in characteristic zero, a k-linear form
T on Mₙ(K) with Σ_m T(X₀, …, [A, X_m], …, X_{k−1}) = 0 for all A is

> **a linear combination of the k! trace monomials.**

**`traceMonomial_independent`.** For k ≤ n the k! trace monomials are linearly independent (any
field), so the coefficients are unique.

**Order four, as asked.**
- **`invariant_quadrilinear_classification`**: for n ≥ 4, in characteristic zero, a 4-linear form
  with T([A,W],X,Y,Z) + T(W,[A,X],Y,Z) + T(W,X,[A,Y],Z) + T(W,X,Y,[A,Z]) = 0 is a linear combination
  of the 24 trace monomials.
- **`invariant_quadrilinear_classification_explicit`**: the same with the 24 terms written out and no
  reference to permutations: six of the shape tr(WXYZ), eight of the shape tr(WXY)·tr(Z), three of
  the shape tr(WX)·tr(YZ), six of the shape tr(WX)·tr(Y)·tr(Z), and tr(W)·tr(X)·tr(Y)·tr(Z).
- **`quadrilinear_trace_monomials_independent`** (and its written-out form): the 24 are independent
  for n ≥ 4.
- **`trace_monomials_dependent_three`**: on 3 × 3 matrices the 24 satisfy a linear relation with all
  coefficients ±1. So n ≥ 4 cannot be lowered in the independence statement.

**A check.** `invariant_trilinear_classification_of_general` specialises the general theorem to
k = 3 and recovers the ninth pass's statement exactly.

**How the proof runs.** Write u(r, c) for the value of T on the matrix units with rows r and
columns c.
1. Invariance under A = E_pq gives one linear relation among the values u (`unit_relation`).
2. Diagonal matchings give the weight condition: u(r, c) vanishes unless every index occurs equally
   often among the rows and the columns (`weight_zero`; characteristic zero).
3. **The vanishing lemma** (`eq_zero_of_reference`): fix k distinct indices a, which needs k ≤ n. An
   invariant form that vanishes on the k! reference families, with columns a and rows a rearranged,
   vanishes everywhere. The weight condition kills every other row pattern over the columns a, and
   an induction on the slots moves the columns away from a one slot at a time.
4. Every trace monomial is invariant, and on the reference families the k! monomials take the values
   of a permutation matrix. Subtracting the matching combination from T leaves a form that step 3
   kills.

## 4 · What it shows, and what it does not

**What it shows.**
- **At the seed, order three is no longer cited.** On M₂ the invariant trilinear forms are the
  combinations of the six trace monomials, five of which form a basis.
- **At every level of the cascade, every order up to the level's size is machine-checked.** For
  Mₙ and every k ≤ n, the invariants of order k are exactly the linear combinations of the k! trace
  monomials, and those are independent. This is the First Fundamental Theorem for matrices in its
  multilinear form, in the range k ≤ n, by an elementary argument on matrix units.
- The order-four statement is available with all 24 terms written out.

**What it does not show.**
- **The case n < k remains cited**, apart from order three, which is now proved for every n. At the
  seed M₂ this means orders four and up; at M₄, orders five and up; at M₁₆, orders seventeen and
  up. In that range the trace monomials are not independent, and the cited theorem says they still
  span. Only two instances of the dependence are proved in Lean (n = 2 at order three, ninth pass;
  n = 3 at order four, this pass).
- **For general k the trace monomial is defined by its index formula.** Its identification with a
  product of traces of words is proved at k = 3 and k = 4 only.
- **The invariance is infinitesimal**, as in the earlier files. That a form invariant under
  conjugation by every invertible matrix satisfies it is standard, and is not formalised here.
- **Characteristic zero.** Other characteristics are not treated.
- **It does not touch the knowledge clause.** That what can be known is what every matching fixes
  is the premise of L7's derivation, and it stays a premise.
- No general Schur–Weyl formalisation was scoped or attempted, as planned.

## 5 · What it means for the Tree

**L7 stays POSTULATE**, pending the founder's ruling on POSTULATE → PARTIAL (seventh pass, §1). The
residue named by the seventh pass was two items: the knowledge clause as a premise, and the higher
orders cited. The second item is now narrower again:

| | Proved in Lean | Still cited |
|---|---|---|
| order 1 | the trace (sixth pass) | — |
| order 2 | every n ≥ 2 (seventh pass) | — |
| order 3 | every n (ninth pass for n ≥ 3; this pass for n = 2) | — |
| order k ≥ 4 | every n ≥ k (this pass) | n < k |

This strengthens the case for that move and does not decide it.

## 6 · Verification record

Built one file at a time with `lake build <module>` from `lean_verify/`, then the whole library.
Both new files build with no warnings.

```
'ChainTheory.Trilinear.eq_zero_of_reference_two' depends on axioms: [propext, Classical.choice, Quot.sound]
'ChainTheory.Trilinear.trilinear_eq_five_monomials_two' depends on axioms: [propext, Classical.choice, Quot.sound]
'ChainTheory.Trilinear.trace_monomials_span_five_two' depends on axioms: [propext, Classical.choice, Quot.sound]
'ChainTheory.Trilinear.invariant_trilinear_classification_two' depends on axioms: [propext, Classical.choice, Quot.sound]
'ChainTheory.Trilinear.trace_monomials_independent_five_two' depends on axioms: [propext, Classical.choice, Quot.sound]
'ChainTheory.Trilinear.refEval_surjective' depends on axioms: [propext, Classical.choice, Quot.sound]
'ChainTheory.Trilinear.refEval_injective' depends on axioms: [propext, Classical.choice, Quot.sound]
'ChainTheory.Trilinear.finrank_invariant_trilinear_two' depends on axioms: [propext, Classical.choice, Quot.sound]
'ChainTheory.Trilinear.trilinear_apply_fin_one' depends on axioms: [propext, Classical.choice, Quot.sound]
'ChainTheory.Trilinear.invariant_trilinear_classification_of_two_le' depends on axioms: [propext, Classical.choice, Quot.sound]
'ChainTheory.Trilinear.invariant_trilinear_classification_all' depends on axioms: [propext, Classical.choice, Quot.sound]
'ChainTheory.Multilinear.eq_zero_of_reference' depends on axioms: [propext, Classical.choice, Quot.sound]
'ChainTheory.Multilinear.traceMonomial_isInvariant' depends on axioms: [propext, Classical.choice, Quot.sound]
'ChainTheory.Multilinear.invariant_multilinear_classification' depends on axioms: [propext, Classical.choice, Quot.sound]
'ChainTheory.Multilinear.traceMonomial_independent' depends on axioms: [propext, Classical.choice, Quot.sound]
'ChainTheory.Multilinear.invariant_quadrilinear_classification' depends on axioms: [propext, Classical.choice, Quot.sound]
'ChainTheory.Multilinear.quadrilinear_trace_monomials_independent' depends on axioms: [propext, Classical.choice, Quot.sound]
'ChainTheory.Multilinear.invariant_quadrilinear_classification_explicit' depends on axioms: [propext, Classical.choice, Quot.sound]
'ChainTheory.Multilinear.quadrilinear_trace_monomials_independent_explicit' depends on axioms: [propext, Classical.choice, Quot.sound]
'ChainTheory.Multilinear.trace_monomials_dependent_three' depends on axioms: [propext, Classical.choice, Quot.sound]
'ChainTheory.Multilinear.invariant_trilinear_classification_of_general' depends on axioms: [propext, Classical.choice, Quot.sound]
```

`decide` appears in the order-four file only for index facts about explicit permutations of three or
four letters (their values, and that the listed 24 or 6 are distinct). The statements about the cited
First Fundamental Theorem (that the trace monomials span when n < k) are taken from the literature
and were not re-derived here.

## 7 · Path B and path F: where the pass paused

**Path B (the joint Higgs and top fit with three generations of neutrino Yukawas).** Not run. The
sources the plan needs were read and cross-checked: the equations of Chamseddine–Connes (JHEP 09
(2012) 104) and the papers it builds on, the measured inputs in their current editions, and the
renormalisation-group equations for the three-generation seesaw. The pre-registration file
`17_path_B_plan.md` is not yet written. Nothing was calculated, fitted or scanned, so no result of
any kind exists for path B. When the pass resumes, the plan is written and committed first, and the
script follows.

**Path F (the read cap through the vacuum).** Not started, beyond a scoping read. No model was built
and nothing was computed.

## Status of the solve paths

| | Path | Status |
|---|---|---|
| A | L9's signature by KO-dimension | attempted, eighth pass: Lorentzian is the only signature reaching total 0; conditional on a Majorana–Weyl premise |
| B | joint (m_H, m_t) fit with three-generation neutrino Yukawas | **not run:** sources read; the plan is not yet written |
| C | Busch's theorem in Lean | done, ninth pass: proved in every finite dimension, with uniqueness of ρ; premise: additivity on effects |
| D | invariants of every order in Lean | **this pass:** order three proved for every n; every order k proved for n ≥ k, with independence; n < k at orders ≥ 4 remains cited; no general Schur–Weyl formalisation scoped |
| E | the gauge group of each real form | attempted, eighth pass: ℍ is the only form giving exactly SU(2) × SU(2); ℂ is not excluded outright |
| F | the read cap through the vacuum | not attempted |

The scoreboard is unchanged: 6 · 13 · 3 · 2.
