"""Relatively open rational polytopes W = F ∩ Δ and the number of lattice points in their dilations.

Δ = {G in R^d : G_c > 0 for all c, sum G < 1} is the open simplex, and F is a rational affine subspace (a
"flat") given by equations A G = h in reduced row echelon form: a tuple of rows (a_1, ..., a_d, h) of Fractions.

E_W(n) = #(nW ∩ Z^d) is a quasi-polynomial in n >= 1 of degree dim W, whose period divides the least common
multiple of the denominators of the vertices of the closure of W (Ehrhart's theorem; for relatively open
polytopes it follows from Ehrhart--Macdonald reciprocity). It is determined in each residue class by dim W + 1
values; `ehrhart` computes them by counting lattice points and checks one more value.

The union of finitely many such sets is counted by closing the family under intersection and using Möbius
inversion on the inclusion order: with c_W = 1 - sum_{W' ⊋ W} c_{W'}, the indicator of the union is
sum_W c_W 1_W, because the sets containing a point x are exactly those containing the smallest one, W_x.
"""
from __future__ import annotations

from fractions import Fraction as Fr
from itertools import combinations, product
from math import lcm


# ---------- flats ----------

def rref(rows, d: int):
    """Reduced row echelon form of rows (a_1..a_d, h); None if inconsistent."""
    A = [[Fr(x) for x in r] for r in rows]
    m, r = len(A), 0
    for c in range(d):
        p = next((i for i in range(r, m) if A[i][c] != 0), None)
        if p is None:
            continue
        A[r], A[p] = A[p], A[r]
        inv = 1 / A[r][c]
        A[r] = [x * inv for x in A[r]]
        for i in range(m):
            if i != r and A[i][c] != 0:
                f = A[i][c]
                A[i] = [x - f * y for x, y in zip(A[i], A[r])]
        r += 1
        if r == m:
            break
    if any(A[i][-1] != 0 for i in range(r, m)):
        return None
    return tuple(tuple(row) for row in A[:r])


def param(E, d: int):
    """G = P + sum_i t_i D_i, one direction for each free (non-pivot) coordinate."""
    piv = [next(c for c in range(d) if row[c] != 0) for row in E]
    free = [c for c in range(d) if c not in piv]
    P = [Fr(0)] * d
    for row, c in zip(E, piv):
        P[c] = row[-1]
    D = []
    for f in free:
        v = [Fr(0)] * d
        v[f] = Fr(1)
        for row, c in zip(E, piv):
            v[c] = -row[f]
        D.append(v)
    return P, D, piv, free


def flat_from_point_dirs(P, D, d: int):
    """Equations of the flat P + span(D)."""
    R = rref([list(map(Fr, row)) + [Fr(0)] for row in D], d) if D else ()
    piv = [next(c for c in range(d) if row[c] != 0) for row in R]
    normals = []
    for f in (c for c in range(d) if c not in piv):
        x = [Fr(0)] * d
        x[f] = Fr(1)
        for row, c in zip(R, piv):
            x[c] = -row[f]
        normals.append(x)
    eqs = [nrm + [sum(a * Fr(b) for a, b in zip(nrm, P))] for nrm in normals]
    return rref(eqs, d) if eqs else ()


def point_eqs(p):
    d = len(p)
    return tuple(tuple([Fr(int(c == r)) for c in range(d)] + [Fr(p[r])]) for r in range(d))


def intersect(E1, E2, d: int):
    if E1 is None or E2 is None:
        return None
    return rref(list(E1) + list(E2), d)


def contains(E_big, E_small, d: int) -> bool:
    return intersect(E_big, E_small, d) == E_small


# ---------- intersection with the simplex ----------

def _constraints(d: int):
    """The closed simplex as a·G <= b."""
    cons = []
    for c in range(d):
        a = [Fr(0)] * d
        a[c] = Fr(-1)
        cons.append((a, Fr(0)))
    cons.append(([Fr(1)] * d, Fr(1)))
    return cons


def vertices(E, d: int):
    """Vertices of the closed polytope F ∩ cl(Δ)."""
    P, D, _, _ = param(E, d)
    k = len(D)
    cons = _constraints(d)
    if k == 0:
        return [tuple(P)] if all(sum(a[c] * P[c] for c in range(d)) <= b for a, b in cons) else []
    T = [([sum(a[c] * v[c] for c in range(d)) for v in D], b - sum(a[c] * P[c] for c in range(d))) for a, b in cons]
    verts = set()
    for S in combinations(range(len(T)), k):
        R = rref([list(T[i][0]) + [T[i][1]] for i in S], k)
        if R is None or len(R) < k:
            continue
        t = [row[-1] for row in R]
        if all(sum(ai * ti for ai, ti in zip(a, t)) <= b for a, b in T):
            verts.add(tuple(P[c] + sum(t[i] * D[i][c] for i in range(k)) for c in range(d)))
    return list(verts)


def nonempty_open(E, d: int) -> bool:
    """Does F meet the open simplex? The centroid of the vertices of F ∩ cl(Δ) lies in its relative interior,
    and a linear inequality that is strict somewhere on a convex set is strict on its relative interior."""
    V = vertices(E, d)
    if not V:
        return False
    g = [sum(v[c] for v in V) / len(V) for c in range(d)]
    return all(x > 0 for x in g) and sum(g) < 1


def period(E, d: int) -> int:
    p = 1
    for v in vertices(E, d):
        for x in v:
            p = lcm(p, x.denominator)
    return p


# ---------- lattice points ----------

def count_points(E, d: int, n: int) -> int:
    """#(n W ∩ Z^d): integer g with g_c >= 1, sum g <= n - 1, g/n in F. Loops over the free coordinates."""
    P, D, piv, free = param(E, d)
    count = 0
    for tv in product(range(1, n), repeat=len(free)):
        if sum(tv) > n - 1:
            continue
        g = [n * P[c] + sum(t * v[c] for t, v in zip(tv, D)) for c in range(d)]
        if all(x.denominator == 1 and x >= 1 for x in g) and sum(g) <= n - 1:
            count += 1
    return count


class QP:
    """Quasi-polynomial: period p and, for each residue r mod p, a polynomial (coefficients, lowest first)."""

    def __init__(self, p: int, polys: dict):
        self.p, self.polys = p, polys

    @staticmethod
    def zero():
        return QP(1, {0: [Fr(0)]})

    def __call__(self, n: int):
        return sum(c * n**i for i, c in enumerate(self.polys[n % self.p]))

    def lift(self, P: int):
        return QP(P, {r: self.polys[r % self.p] for r in range(P)})

    def __add__(self, other):
        P = lcm(self.p, other.p)
        a, b = self.lift(P), other.lift(P)
        out = {}
        for r in range(P):
            x, y = a.polys[r], b.polys[r]
            out[r] = [(x[i] if i < len(x) else 0) + (y[i] if i < len(y) else 0) for i in range(max(len(x), len(y)))]
        return QP(P, out)

    def scale(self, c):
        return QP(self.p, {r: [c * x for x in v] for r, v in self.polys.items()})


def interpolate(xs, ys):
    """Coefficients (lowest first) of the polynomial of degree < len(xs) through the points (Lagrange)."""
    m = len(xs)
    coeffs = [Fr(0)] * m
    for i in range(m):
        basis = [Fr(1)]
        denom = Fr(1)
        for j in range(m):
            if j != i:
                basis = [Fr(0)] + basis  # multiply by (t - x_j)
                for k in range(len(basis) - 1):
                    basis[k] -= xs[j] * basis[k + 1]
                denom *= xs[i] - xs[j]
        for k in range(m):
            coeffs[k] += ys[i] * basis[k] / denom
    return coeffs


def ehrhart(E, d: int) -> QP:
    k = d - len(E)
    p = period(E, d)
    if k == 0:
        inside = nonempty_open(E, d)
        return QP(p, {r: [Fr(int(r == 0 and inside))] for r in range(p)})
    polys = {}
    for r in range(p):
        ns = [r + p * i for i in range(k + 3) if r + p * i >= 1][:k + 2]
        ys = [count_points(E, d, n) for n in ns]
        co = interpolate(ns[:k + 1], ys[:k + 1])
        assert sum(c * ns[-1] ** i for i, c in enumerate(co)) == ys[-1], ("Ehrhart check failed", E, r)
        polys[r] = co
    return QP(p, polys)


# ---------- unions ----------

def closure_under_intersection(sets, d: int):
    S = set(sets)
    frontier, allv = list(S), list(S)
    while frontier:
        new = []
        for A in frontier:
            for B in allv:
                if A == B:
                    continue
                C = intersect(A, B, d)
                if C is None or C in S or not nonempty_open(C, d):
                    continue
                S.add(C)
                new.append(C)
        allv, frontier = list(S), new
    return list(S)


def mobius_coeffs(L, d: int) -> dict:
    c = {}
    for W in sorted(L, key=lambda E: len(E)):  # larger dimension first
        c[W] = 1 - sum(cw for W2, cw in c.items() if len(W2) < len(W) and contains(W2, W, d))
    return c


def union_count(pos_sets, points, d: int) -> QP:
    """Quasi-polynomial counting the lattice points in the union of positive-dimensional pieces and points."""
    L = closure_under_intersection(pos_sets, d)
    pos = [W for W in L if d - len(W) > 0]
    c = mobius_coeffs(pos, d)
    total = QP.zero()
    for W, cw in c.items():
        if cw:
            total = total + ehrhart(W, d).scale(cw)
    pts = {tuple(row[-1] for row in W) for W in L if len(W) == d} | {tuple(p) for p in points}
    by_den = {}
    for p in pts:
        if not (all(x > 0 for x in p) and sum(p) < 1):
            continue
        cp = 1 - sum(cw for W, cw in c.items() if cw and all(
            sum(row[i] * p[i] for i in range(d)) == row[-1] for row in W))
        if cp:
            den = 1
            for x in p:
                den = lcm(den, x.denominator)
            by_den[den] = by_den.get(den, 0) + cp
    for den, cp in by_den.items():
        total = total + QP(den, {r: [Fr(cp if r == 0 else 0)] for r in range(den)})
    return total
