#!/usr/bin/env python3
"""Path A — L9's signature by KO-dimension (exact arithmetic).

For each signature (p, q) with p + q = 4 this builds the complex Dirac representation of the real Clifford
algebra Cl(p, q) on C^4 (p generators square to +1, q generators square to -1), its chirality gamma (gamma^2 = 1),
and EVERY antilinear J = C.conj with J g_a = e' g_a J for all four generators, for both e' = +1 and e' = -1.
It then reads off the signs
    J^2 = e,      J g_a = e' g_a J,      J gamma = e'' gamma J
and the KO-dimension they name in Connes' table (even dimensions; both e' columns are listed, as in
Connes, "Noncommutative geometry and the standard model with neutrino mixing", JHEP 11 (2006) 081, and
Barrett, J. Math. Phys. 48 (2007) 012303):
    n = 0: (e, e', e'') = (+, +, +) or (+, -, +)
    n = 2: (-, +, -) or (+, -, -)
    n = 4: (-, +, +) or (-, -, +)
    n = 6: (+, +, -) or (-, -, -)
The Tree's finite geometry has KO-dimension 6 (founder ruling, 27 September 2026). KO-dimensions add under
products, so the total is (spacetime + 6) mod 8. Total 0 is the dimension in which a Majorana condition (J^2 = +1)
and a Weyl condition (J commutes with gamma) can be imposed together (Barrett 2007).

Controls: the solution space for C must be one-dimensional in every case (the representation is irreducible),
and the two e' columns must name the same KO-dimension.
Run: python3 -I scripts/chain_theory/l9_signature_ko_dimension.py
"""
import itertools
import sympy as sp

I = sp.I
s0 = sp.eye(2)
sx = sp.Matrix([[0, 1], [1, 0]])
sy = sp.Matrix([[0, -I], [I, 0]])
sz = sp.Matrix([[1, 0], [0, -1]])
kron = sp.kronecker_product
# four anticommuting Hermitian matrices squaring to +1 (the Euclidean generators)
E = [kron(sx, s0), kron(sy, s0), kron(sz, sx), kron(sz, sy)]
TABLE = {(1, 1, 1): 0, (1, -1, 1): 0, (-1, 1, -1): 2, (1, -1, -1): 2,
         (-1, 1, 1): 4, (-1, -1, 1): 4, (1, 1, -1): 6, (-1, -1, -1): 6}


def generators(p, q):
    """p generators with square +1, then q generators with square -1."""
    return [E[a] if a < p else I * E[a] for a in range(4)]


def real_structures(g, eprime):
    """All C with (C.conj) g_a = eprime g_a (C.conj), i.e. C conj(g_a) = eprime g_a C."""
    c = sp.symbols('c0:16')
    C = sp.Matrix(4, 4, c)
    eqs = []
    for ga in g:
        eqs += list(C * ga.conjugate() - eprime * ga * C)
    sol = sp.linsolve(eqs, c)
    (vec,) = sol
    free = sorted(set().union(*[v.free_symbols for v in vec]), key=str)
    return C, c, vec, free


def analyse(p, q):
    g = generators(p, q)
    for a, b in itertools.combinations_with_replacement(range(4), 2):
        anti = g[a] * g[b] + g[b] * g[a]
        want = (2 if a < p else -2) * sp.eye(4) if a == b else sp.zeros(4)
        assert sp.simplify(anti - want) == sp.zeros(4)
    omega = g[0] * g[1] * g[2] * g[3]
    w2 = sp.simplify(omega * omega)
    gamma = omega if w2 == sp.eye(4) else I * omega
    assert sp.simplify(gamma * gamma) == sp.eye(4)
    for ga in g:
        assert sp.simplify(gamma * ga + ga * gamma) == sp.zeros(4)
    out = {}
    for ep in (1, -1):
        C, c, vec, free = real_structures(g, ep)
        assert len(free) == 1, (p, q, ep, free)           # control: unique up to a scalar
        Cm = sp.Matrix(4, 4, [v.subs(free[0], 1) for v in vec])
        J2 = sp.simplify(Cm * Cm.conjugate())              # J^2 = C conj(C)
        assert J2 in (sp.eye(4), -sp.eye(4)) or sp.simplify(J2 - J2[0, 0] * sp.eye(4)) == sp.zeros(4)
        lam = sp.simplify(J2[0, 0])
        assert lam.is_real and lam != 0
        e = 1 if lam > 0 else -1                           # rescaling C by a phase cannot change this sign
        Jg = sp.simplify(Cm * gamma.conjugate() - gamma * Cm)
        e2 = 1 if Jg == sp.zeros(4) else -1
        if e2 == -1:
            assert sp.simplify(Cm * gamma.conjugate() + gamma * Cm) == sp.zeros(4)
        out[ep] = (e, ep, e2, TABLE[(e, ep, e2)])
    assert out[1][3] == out[-1][3]                         # control: both columns name one KO-dimension
    return out


if __name__ == "__main__":
    sg = lambda x: "+" if x > 0 else "-"
    print("PATH A — KO-dimension of each signature on Cl_4, and the total with the Tree's finite KO-dimension 6")
    print("  (p, q) = (generators squaring to +1, generators squaring to -1)\n")
    print("  (p,q)   kind         e'=+1 column     e'=-1 column     KO-dim   total with 6   Majorana-Weyl (total 0)?")
    kinds = {(4, 0): "definite", (0, 4): "definite", (2, 2): "split", (3, 1): "Lorentzian", (1, 3): "Lorentzian"}
    res = {}
    for pq in [(4, 0), (0, 4), (2, 2), (3, 1), (1, 3)]:
        out = analyse(*pq)
        n = out[1][3]
        tot = (n + 6) % 8
        res[pq] = (n, tot)
        col = lambda t: f"({sg(t[0])},{sg(t[1])},{sg(t[2])})"
        print(f"  {pq}   {kinds[pq]:<11}  {col(out[1])} -> {out[1][3]}     {col(out[-1])} -> {out[-1][3]}     "
              f"{n}        {tot}              {'YES' if tot == 0 else 'no'}")
    print("\n  controls: the real structure is unique up to a scalar in all ten cases; the two e' columns agree in all five.")
    print("  check against (q - p) mod 8:", all(res[(p, q)][0] == (q - p) % 8 for (p, q) in res))
    print("\nREADING")
    print("  definite (4,0), (0,4): KO-dimension 4, total 2 under either labelling.")
    print("  split (2,2):           KO-dimension 0, total 6 under either labelling.")
    print("  Lorentzian:            KO-dimension 6 or 2, total 4 or 0. The two values are the two labellings of ONE")
    print("                         Lorentzian geometry: g_a -> i g_a exchanges (3,1) and (1,3).")
    print("  So total 0 is reached ONLY by a Lorentzian signature, in the labelling with one generator squaring to +1")
    print("  and three to -1, which is Cl(1,3), the Tree's own L9 object.")
