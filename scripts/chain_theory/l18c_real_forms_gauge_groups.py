#!/usr/bin/env python3
"""Path E — the gauge group each real form of the left summand M_4 gives.

Chamseddine-Connes (J. Geom. Phys. 58 (2008) 38) take the left summand of M_4 (+) M_4 in its quaternionic
real form M_2(H) as a hypothesis ("quaternion linearity"); the grading then has even part H_R (+) H_L
(their Prop. 3.2), whose unitaries are SU(2)_R x SU(2)_L. The Tree's own `realForm_not_determined` says the
complexification M_4(C) cannot fix the real form. This script asks what each candidate gives instead.

For each real form F of M_4(C) -- M_2(H), M_4(R), and M_4(C) itself -- and each grading g in F (g^2 = 1,
g self-adjoint) with eigenvalue multiplicities (2,2) or (1,3), it computes exactly:
  * the even subalgebra  F_even = {x in F : x g = g x}        (real dimension)
  * its unitary Lie algebra u = {x in F_even : x* = -x}        (real dimension)
  * the centre of u (the abelian U(1) factors)                 (real dimension)
  * the derived algebra [u, u] (the semisimple part)           (real dimension)
  * whether the semisimple part acts on each graded half as an irreducible doublet
Everything is linear algebra over Q(i) on explicit integer bases; ranks are computed exactly with sympy.
Control: the ungraded unitary algebras must have dimensions 10 (sp(2)), 6 (so(4)), 16 (u(4)).
Run: python3 -I scripts/chain_theory/l18c_real_forms_gauge_groups.py
"""
import itertools
import sympy as sp

I = sp.I
N = 4
E = lambda i, j: sp.Matrix(N, N, lambda a, b: 1 if (a, b) == (i, j) else 0)
UNITS = [E(i, j) for i in range(N) for j in range(N)]
# quaternionic structure on C^4 = H^2:  j(v) = Jq conj(v),  Jq^2 = -1
Jq = sp.kronecker_product(sp.eye(2), sp.Matrix([[0, -1], [1, 0]]))


def real_basis(form):
    """A real basis of the real form inside M_4(C), as 4x4 matrices."""
    if form == "M4(C)":
        return UNITS + [I * u for u in UNITS]
    if form == "M4(R)":
        return UNITS
    if form == "M2(H)":   # x Jq = Jq conj(x): solve over the real span of UNITS and i*UNITS
        cand = UNITS + [I * u for u in UNITS]
        t = sp.symbols('t0:32', real=True)
        X = sum((t[k] * cand[k] for k in range(32)), sp.zeros(N))
        eqs = []
        for z in (X * Jq - Jq * X.conjugate()):
            eqs += [sp.re(z), sp.im(z)]
        sol = sp.linsolve(eqs, t)
        (vec,) = sol
        free = sorted(set().union(*[v.free_symbols for v in vec]), key=str)
        return [sum((vec[k].subs({f: (1 if f == g else 0) for f in free}) * cand[k] for k in range(32)), sp.zeros(N))
                for g in free]
    raise ValueError(form)


def realvec(m):
    return [sp.re(z) for z in m] + [sp.im(z) for z in m]


def rdim(mats):
    return sp.Matrix([realvec(m) for m in mats]).rank() if mats else 0


def subspace(basis, conditions):
    """Real-linear combinations of `basis` satisfying the real-linear `conditions` (each maps a matrix to a matrix that must vanish)."""
    t = sp.symbols(f't0:{len(basis)}', real=True)
    X = sum((t[k] * basis[k] for k in range(len(basis))), sp.zeros(N))
    eqs = []
    for cond in conditions:
        for z in cond(X):
            eqs += [sp.expand(sp.re(z)), sp.expand(sp.im(z))]
    (vec,) = sp.linsolve(eqs, t)
    free = sorted(set().union(*[v.free_symbols for v in vec]), key=str)
    return [sum((vec[k].subs({f: (1 if f == g else 0) for f in free}) * basis[k] for k in range(len(basis))), sp.zeros(N))
            for g in free]


def lie_data(u):
    centre = subspace(u, [lambda X, y=y: X * y - y * X for y in u]) if u else []
    brackets = [a * b - b * a for a, b in itertools.combinations(u, 2)]
    return len(u), len(centre), rdim(brackets)


def doublets(u, g):
    """Does the derived algebra act irreducibly (commutant = scalars) on each 2-dimensional eigenspace of g?"""
    brackets = [a * b - b * a for a, b in itertools.combinations(u, 2)]
    if rdim(brackets) == 0:
        return False
    out = []
    for sign in (1, -1):
        P = (sp.eye(N) + sign * g) / 2
        if P.rank() != 2:
            return None
        # complex commutant of the restricted action inside P M_4 P
        c = sp.symbols('c0:16')
        C = P * sp.Matrix(N, N, c) * P
        eqs = []
        for b in brackets:
            eqs += list(sp.expand(C * (P * b * P) - (P * b * P) * C))
        (vec,) = sp.linsolve(eqs, c)
        Cs = C.subs(dict(zip(c, vec)))
        out.append(len(Cs.free_symbols) == 1)
    return all(out)


GRADINGS = {"(2,2)": sp.diag(1, 1, -1, -1), "(1,3)": sp.diag(1, -1, -1, -1)}

if __name__ == "__main__":
    print("PATH E — the unitary (gauge) Lie algebra each real form of the left summand M_4 gives\n")
    print("  control, ungraded unitary algebras:")
    for form, want in (("M2(H)", 10), ("M4(R)", 6), ("M4(C)", 16)):
        B = real_basis(form)
        u = subspace(B, [lambda X: X + X.H])
        print(f"    {form}: real dim {len(B):>2}, unitary algebra dim {len(u):>2} (expected {want})")
        assert len(u) == want
    print("\n  form    grading  in form?  even part dim  unitary dim  centre (U(1)s)  semisimple dim  doublets on each half")
    for form in ("M2(H)", "M4(C)", "M4(R)"):
        B = real_basis(form)
        for name, g in GRADINGS.items():
            inform = rdim(B + [g]) == rdim(B)
            if not inform:
                print(f"  {form:<7} {name}    no        (this grading is not an element of the real form)")
                continue
            even = subspace(B, [lambda X, g=g: X * g - g * X])
            u = subspace(even, [lambda X: X + X.H])
            d, z, ss = lie_data(u)
            db = doublets(u, g)
            print(f"  {form:<7} {name}    yes       {len(even):>2}             {d:>2}           {z}               {ss}"
                  f"               {'yes' if db else ('n/a' if db is None else 'no')}")
    print("\nREADING")
    print("  M2(H), (2,2): even part H (+) H, unitaries su(2) (+) su(2): dimension 6, no U(1) factor, a doublet on each half.")
    print("  M4(C), (2,2): even part M2(C) (+) M2(C), unitaries u(2) (+) u(2): the same su(2) (+) su(2) plus TWO extra U(1)s.")
    print("  M4(R), (2,2): even part M2(R) (+) M2(R), unitaries so(2) (+) so(2): abelian; no SU(2) at all.")
