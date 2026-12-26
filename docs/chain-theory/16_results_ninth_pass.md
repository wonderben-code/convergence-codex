# Results — ninth pass: paths C and D (Busch's theorem for L21; degree-three invariants for L7)

**Date:** 26 December 2026. The seventh pass listed six solve paths (A–F). The eighth pass attempted
A and E. This pass attempts C (§§1–4) and D (§§5–8). Both are Lean proofs.
- Lean: `lean_verify/chain_theory/L21BuschEffects.lean` and
  `lean_verify/chain_theory/L7DegreeThreeInvariants.lean`, both in the `ChainTheory` library, which
  builds whole (`lake build ChainTheory`, 8255 jobs).
- Every theorem named below depends only on `propext`, `Classical.choice` and `Quot.sound`
  (`#print axioms`, output in §9). No `sorry`, no `native_decide`.
- No grade changes.

## 1 · Path C: what was attempted

**L21's residue.** The Born row of the Tree rests on Gleason's theorem, which is cited and not
proved in the estate. The seventh pass derived the Born square a second way, from the commutant of
the matchings, up to one interpretive step: reading the weight left on the GNS vector as a
probability.

**The idea of path C.** Busch (Phys. Rev. Lett. 91 (2003) 120403; the same result was found
independently by Caves, Fuchs, Manne and Renes, Found. Phys. 34 (2004) 193) proved a theorem of
Gleason's kind with a short proof, by asking for more at the start. Gleason assumes probabilities
are additive on orthogonal *projections*. Busch assumes they are additive on *effects*: the
Hermitian matrices E with 0 ≤ E ≤ 1, which are the general yes/no outcomes of a measurement,
unsharp ones included. From that premise the trace rule follows by linear algebra.

## 2 · The theorem (Lean)

**`busch_effects_trace`.** Let `v` assign a real number to every effect on a finite-dimensional
complex space, with
1. `v E ≥ 0` for every effect `E`,
2. `v 1 = 1`,
3. `v (E + F) = v E + v F` whenever `E`, `F` and `E + F` are effects.

Then there is a positive semidefinite `ρ` with `tr ρ = 1` such that

> **v(E) = tr(ρE) for every effect E.**

**`busch_effects_trace_unique`.** That `ρ` is unique (via `density_unique`: two matrices with the
same trace pairing against every effect are equal).

**`busch_effects_trace_fin`.** The same statement written for n × n matrices with `v` valued in
[0, 1]. The upper bound is not a needed premise: `IsAssignment.le_one` derives it from 1–3.

The theorem is proved for matrices over any finite index type, so in every finite dimension.

**How the proof runs** (it follows Busch):
1. Additivity gives `v (q·E) = q·v E` for rational q in [0, 1] (`nat_smul`, `rat_smul`).
2. Positivity with additivity gives monotonicity (`mono`), and monotonicity carries step 1 to every
   real t in [0, 1] by squeezing between rationals (`real_smul`). No continuity is assumed.
3. Every Hermitian A lies between −c and c for some c > 0 (`exists_isBound`, by the spectral
   theorem), so (A + c)/(2c) is an effect. The number 2c·v((A + c)/(2c)) − c does not depend on c
   (`W_indep`). It defines an extension of `v` that is additive and real-homogeneous on Hermitian
   matrices, non-negative on positive semidefinite ones, and equal to `v` on effects
   (`ext_add`, `ext_smul`, `ext_nonneg`, `ext_effect`).
4. The extension becomes a complex-linear functional on all matrices (`functional`), and every such
   functional is X ↦ tr(ρX) (`trace_density_mul`). Positivity makes ρ positive semidefinite
   (`density_posSemidef`); `v 1 = 1` gives tr ρ = 1 (`density_trace`).

## 3 · What it shows, and what it does not

**What it shows.**
- **The trace rule is now a theorem of the estate, under one stated premise.** If probabilities are
  assigned to effects additively, they are tr(ρE) for a unique density matrix ρ. "Gleason, cited" can
  be replaced by "Busch, proved" in the Born row, with the premise named.
- **It holds in dimension 2.** Gleason's theorem fails for a single qubit: in dimension 2 there are
  additive assignments on projections that are not of the trace form. Busch's theorem has no such
  exception. The Tree's seed is M₂(ℂ), the algebra of one qubit, so this is the version that applies
  at the seed.

**What it does not show.**
- **It does not derive the premise.** Additivity on all effects is assumed. It is a stronger
  assumption than Gleason's, because effects include unsharp outcomes and the assignment is required
  not to depend on which measurement an effect belongs to. That is a physical premise, not a theorem
  of the Tree.
- **It does not say which ρ.** The theorem gives existence and uniqueness of ρ for a given
  assignment. It does not connect ρ to the state the Tree's lineages build. The seventh pass's
  commutant result does that for the twirled vector state; the two results are not yet joined in one
  statement.
- **It does not say that outcomes have probabilities at all.** That there is an assignment `v` to
  begin with is the interpretive step, the same one the seventh pass named.
- It is finite-dimensional. Nothing here treats infinite dimension, where Busch's argument also
  needs countable additivity.

## 4 · What it means for the Tree (path C)

**L21 stays PARTIAL.** Its Born row now has two independent supports, each with one premise named:

| Route | Gives | Rests on |
|---|---|---|
| seventh pass, commutant of the matchings (Lean) | the Born square as the weight on the GNS vector | reading that weight as a probability |
| this pass, Busch's theorem (Lean) | the trace rule tr(ρE), ρ unique, in every finite dimension | probabilities assigned to effects additively |

A proposed rewording of the Born-rule part of assumptions-ledger entry 59, for the founder's ruling
and not enacted here: *in every finite dimension the trace form of the Born rule follows from one
premise, that probabilities are assigned to effects additively: they are then tr(ρE) for a unique
density matrix ρ, and that is a machine-checked theorem. Which ρ the Tree's lineages build is not
derived by it.* Entry 59 also cites Wigner's theorem; nothing in this pass proves it, so it stays
cited. This bears on the pending ruling on narrowing entry 59 (seventh pass, §2) and does not decide
it.

## 5 · Path D: what was attempted

**L7's residue.** The Tree's third lineage, the pairing ⟨·,·⟩, is derived from the first two under
the knowledge clause: what can be known is what every matching fixes. The sixth pass proved in Lean
that at order one the only thing every matching fixes is the trace. The seventh pass proved order
two: the invariant pairings are α·tr(XY) + β·tr(X)·tr(Y). Orders three and higher were cited (the
First Fundamental Theorem for matrices; Procesi, Adv. Math. 19 (1976) 306), with an exact check for
n, k ≤ 3.

**The idea of path D.** Push the same matrix-unit method one order further.

## 6 · The theorem (Lean)

**`invariant_trilinear_classification`.** For every n ≥ 3, in characteristic zero, a trilinear form
T on Mₙ(K) that is invariant under every matching, in the form
T([A,X],Y,Z) + T(X,[A,Y],Z) + T(X,Y,[A,Z]) = 0, is

> **c₁·tr(XYZ) + c₂·tr(XZY) + c₃·tr(XY)·tr(Z) + c₄·tr(XZ)·tr(Y) + c₅·tr(YZ)·tr(X) + c₆·tr(X)·tr(Y)·tr(Z).**

These are the six trace monomials, one for each permutation of three letters.

**`trace_monomials_independent`.** For n ≥ 3 the six are linearly independent, so the coefficients
are unique.

**`trace_monomials_dependent_two`.** At n = 2 the six satisfy one linear relation, the signed sum
over the six permutations (the polarised Cayley–Hamilton identity). So n ≥ 3 is the exact range in
which the six are independent.

**How the proof runs.** Write u for the values of the form on triples of matrix units.
1. Invariance under A = E_pq gives one linear relation among the values u (`unit_relation`).
2. Diagonal matchings give a weight condition: u vanishes unless the row indices are a rearrangement
   of the column indices (`weight_zero`). Applying it is the one place characteristic zero is used:
   the counts 1, 2 and 3 must be non-zero in K.
3. **The vanishing lemma** (`eq_zero_of_reference`): an invariant form that vanishes on the six
   reference triples, those with column indices (0, 1, 2), vanishes everywhere. The weight condition
   kills every other row pattern over those columns; then three applications of the relation move
   the columns (0, 1, 2) to arbitrary (a, b, c), one column at a time. Three distinct indices are
   needed, which is where n ≥ 3 enters.
4. The six monomials are invariant, and their values on the six reference triples form the identity
   matrix. Subtracting the right combination from T leaves a form that step 3 kills.

## 7 · What it shows, and what it does not

**What it shows.** What every matching fixes is now machine-checked at orders one and two, and at
order three for n ≥ 3: the trace, the two pairings built from it, and the six trace monomials. At
each of these the invariants are exactly the linear combinations of products of traces of words, as
the First Fundamental Theorem says.

**What it does not show.**
- **Orders four and higher remain cited.** The method extends in principle, with k! monomials and
  n ≥ k at order k, but the general statement for all k is a different kind of proof (Schur–Weyl
  duality) and is not attempted here.
- **n = 2 at order three is not covered.** The proof needs three distinct indices. The cited
  theorem says the six monomials still span the invariants at n = 2, with the one relation above;
  that spanning statement is not proved here. The Tree's seed is M₂(ℂ), so at the seed itself order
  three stays cited. At the cascade's next levels, M₄ and M₁₆, the theorem applies.
- **The invariance is infinitesimal.** As in the bilinear file, the hypothesis is the derivative
  form of invariance under conjugation. That a form invariant under conjugation by every invertible
  matrix satisfies it is standard, and is not formalised here.
- **It does not touch the knowledge clause.** That what can be known is what every matching fixes
  is the premise of L7's derivation, and it stays a premise.

## 8 · What it means for the Tree (path D)

**L7 stays POSTULATE**, pending the founder's ruling on POSTULATE → PARTIAL (seventh pass, §1). The
residue named by the seventh pass was two items: the knowledge clause as a premise, and the higher
orders cited.
The second item is now narrower: order three is proved for n ≥ 3, and what remains cited is order
three at n = 2 and every order from four up. This strengthens the case for that move and does
not decide it.

## 9 · Verification record

Built one file at a time with `lake build <module>` from `lean_verify/`, then the whole library.
Both new files build with no warnings.

```
'ChainTheory.Busch.busch_effects_trace' depends on axioms: [propext, Classical.choice, Quot.sound]
'ChainTheory.Busch.busch_effects_trace_fin' depends on axioms: [propext, Classical.choice, Quot.sound]
'ChainTheory.Busch.density_unique' depends on axioms: [propext, Classical.choice, Quot.sound]
'ChainTheory.Busch.busch_effects_trace_unique' depends on axioms: [propext, Classical.choice, Quot.sound]
'ChainTheory.Trilinear.invariant_trilinear_classification' depends on axioms: [propext, Classical.choice, Quot.sound]
'ChainTheory.Trilinear.trace_monomials_independent' depends on axioms: [propext, Classical.choice, Quot.sound]
'ChainTheory.Trilinear.eq_zero_of_reference' depends on axioms: [propext, Classical.choice, Quot.sound]
'ChainTheory.Trilinear.trace_monomials_dependent_two' depends on axioms: [propext, Classical.choice, Quot.sound]
```

The four literature references (Busch 2003; Caves, Fuchs, Manne and Renes 2004; Procesi 1976;
Gleason, J. Math. Mech. 6 (1957) 885) were checked against their publisher records for this pass.
The statements about them above (what Gleason assumes, that his theorem fails in dimension 2, what
the First Fundamental Theorem says at n = 2) are taken from the literature and were not re-derived
here, apart from the n = 2 relation, which is proved.

## Status of the solve paths

| | Path | Status |
|---|---|---|
| A | L9's signature by KO-dimension | attempted, eighth pass: Lorentzian is the only signature reaching total 0; conditional on a Majorana–Weyl premise |
| B | joint (m_H, m_t) fit with three-generation neutrino Yukawas | not attempted |
| C | Busch's theorem in Lean | **done, this pass:** proved in every finite dimension, with uniqueness of ρ; premise: additivity on effects |
| D | degree-3 invariants in Lean | **degree 3 done for n ≥ 3, this pass,** with independence; n = 2 at order three and all orders ≥ 4 remain cited; scoping a general Schur–Weyl / First Fundamental Theorem formalisation is not started |
| E | the gauge group of each real form | attempted, eighth pass: ℍ is the only form giving exactly SU(2) × SU(2); ℂ is not excluded outright |
| F | the read cap through the vacuum | not attempted |

The scoreboard is unchanged: 6 · 13 · 3 · 2.
