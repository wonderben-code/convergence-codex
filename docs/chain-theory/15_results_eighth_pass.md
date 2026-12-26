# Results — eighth pass: path A, L9's signature by KO-dimension

**Date:** 26 December 2026. The seventh pass listed six solve paths (A–F). This pass attempts path A.
- Script: `scripts/chain_theory/l9_signature_ko_dimension.py` (exact symbolic arithmetic).
- No Lean in this pass, and no grade changes.

## 1 · What was attempted

**L9's residue.** The Tree reads spacetime at the cascade's second level, on the Clifford algebra of
a four-dimensional form. The scoreboard records what is proved and what is not:
- `Cl(1,3;ℝ) ≃ M₂(ℍ)`, and the split signature (2,2) is excluded structurally;
- but (4,0) and (0,4) give the *same* algebra M₂(ℍ) (`LorentzianChosen.three_signatures_one_algebra`),
  so no property of the Clifford algebra alone selects Lorentzian over Riemannian. That choice is a
  postulate.

R7 (v1 of *The Refined Gaps*) excluded the definite signatures by a different argument, and left the
choice among the indefinite ones.

**The idea of path A.** A real spectral triple has more structure than its algebra: a real structure
J and a chirality γ, whose three signs name a *KO-dimension* mod 8. The Tree's finite geometry has
KO-dimension 6 (ruled on 27 September 2026, following Chamseddine–Connes). KO-dimensions add under
products. Barrett (J. Math. Phys. 48 (2007) 012303) observed that with an internal space of signature
6, a Lorentzian spacetime removes the fermion doubling. So: compute the KO-dimension of every
signature on Cl₄ and add 6.

## 2 · The computation

For each signature (p, q), with p generators squaring to +1 and q squaring to −1, the script builds
the Dirac representation on ℂ⁴ and the chirality γ (γ² = 1), then solves exactly for **every**
antilinear J with J·g_a = ε′·g_a·J on all four generators, for both ε′ = +1 and ε′ = −1. It reads
off J² = ε and J·γ = ε″·γ·J, and looks the signs up in Connes' table.

| (p, q) | kind | signs (ε, ε′, ε″), ε′ = +1 | signs, ε′ = −1 | KO-dimension | total with the finite 6 |
|---|---|---|---|---|---|
| (4, 0) | definite | (−, +, +) | (−, −, +) | 4 | 2 |
| (0, 4) | definite | (−, +, +) | (−, −, +) | 4 | 2 |
| (2, 2) | split | (+, +, +) | (+, −, +) | 0 | 6 |
| (3, 1) | Lorentzian | (+, +, −) | (−, −, −) | 6 | 4 |
| (1, 3) | Lorentzian | (−, +, −) | (+, −, −) | 2 | **0** |

**Controls.**
- In all ten cases the real structure is unique up to a scalar (the solution space is
  one-dimensional), so there is no choice of J being made.
- The KO-dimension equals (q − p) mod 8 in every case, the known rule.
- The two ε′ columns name the same KO-dimension. This is a consistency check, not an independent
  one: the second J is the first composed with γ.

## 3 · What it shows

1. **The KO-dimension separates what the algebra cannot.** Cl(1,3), Cl(4,0) and Cl(0,4) are the same
   algebra, M₂(ℍ), and J² = −1 in all three. They differ in one sign: J commutes with γ in the
   definite signatures and anticommutes with it in the Lorentzian one. So the real structure together
   with the chirality distinguishes Lorentzian from Riemannian where the Clifford algebra alone
   provably does not.
2. **A total of 0 is reached only by a Lorentzian signature.** The definite signatures give 2 and the
   split signature gives 6, whichever way the generators are labelled. The Lorentzian signature gives
   0 or 4.
3. **It is reached in the Tree's own labelling.** The two Lorentzian rows are one geometry labelled
   two ways: multiplying every generator by i exchanges (3,1) and (1,3). The total is 0 for Cl(1,3),
   one generator squaring to +1 and three to −1, which is the object L9 already uses.

**Total 0 is the dimension with signs (+, +, +):** J² = +1 and J commutes with γ. There, and only
there among the five rows, a Majorana condition (Jψ = ψ) and a Weyl condition (γψ = ψ) can be imposed
together on the product geometry. That is the condition Barrett uses to remove the doubling.

## 4 · What it does not show

- **It is conditional on a premise.** The result is: *if* the fermions of the product geometry obey a
  Majorana–Weyl condition, *then*, given the finite KO-dimension 6, spacetime is Lorentzian. The
  premise is physics, not a theorem of the Tree.
- **It does not exclude the Euclidean route on its own.** Connes (JHEP 11 (2006) 081) resolves the
  fermion doubling in the Euclidean setting with the same finite KO-dimension 6, where the total is
  2. So "no fermion doubling" alone does not select Lorentzian. "A Majorana–Weyl condition" does.
  (That statement about Connes' paper is taken from the literature and was not re-derived here.)
- **The labelling is a convention about the Dirac operator.** Passing from g_a to i·g_a changes the
  total from 0 to 4. In Lorentzian signature the Dirac operator is not self-adjoint, so this
  convention is not fixed by self-adjointness as it is in the Euclidean case. The Tree's L9 fixes it
  by using Cl(1,3). A sceptical reader should treat "total 0" as holding in that labelling, and the
  robust statement as point 2 of §3.
- **Barrett's paper was checked only at the level of its abstract** for this pass. The table above is
  computed here and does not depend on it.
- It is finite linear algebra on ℂ⁴. Nothing here constructs a Lorentzian spectral triple.

## 5 · What it means for the Tree

**L9 stays PARTIAL.** Its residue can now be stated more narrowly than "Lorentzian over Riemannian is
a postulate". Three independent routes bear on it:

| Route | Excludes | Rests on |
|---|---|---|
| the Clifford algebra (the estate) | split (2,2) | a theorem |
| R7, integer isometries of the lattice | definite (4,0), (0,4) | Chain Theory's existence argument |
| this pass, KO-dimension | definite **and** split | the KO-6 ruling and a Majorana–Weyl condition |

A proposed rewording of the residue, for the founder's ruling and not enacted here: *Lorentzian
signature follows from the ruled finite KO-dimension 6 together with a Majorana–Weyl condition on the
fermions; that condition is a named physical premise.*

**A compatibility worth recording.** Barrett's abstract reports that the Lorentzian formulation with
internal signature 6 admits right-handed neutrinos with the mass terms of the see-saw mechanism. The
Tree's Higgs chain (L11 + L13 → σ → m_H, third to seventh passes) relies on exactly such a Majorana
entry: at the quark–lepton Yukawa relation it is the only thing that violates the Pati–Salam
first-order condition, and it is what generates σ. So the setting that selects the Lorentzian
signature here is compatible with the one the Higgs chain already uses. This is an observation about
consistency, not a derivation of the premise.

## Status of the solve paths

| | Path | Status |
|---|---|---|
| A | L9's signature by KO-dimension | **attempted, this pass:** Lorentzian is the only signature reaching total 0; conditional on the premise in §4 |
| B | joint (m_H, m_t) fit with three-generation neutrino Yukawas | not attempted |
| C | Busch's theorem in Lean | not attempted |
| D | degree-3 invariants in Lean | not attempted |
| E | the gauge group of each real form | not attempted |
| F | the read cap through the vacuum | not attempted |

The scoreboard is unchanged: 6 · 13 · 3 · 2.
