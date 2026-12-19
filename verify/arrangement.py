"""Exact enumeration of the intersection points of the complete line arrangement of the regular n-gon.

This enumeration does not use the classification of Paper I; it checks the formulas independently.

Vertices are v_k = exp(2 pi i k / n), and L(i, j) is the line through v_i and v_j.
Three lines L(i1, j1), L(i2, j2), L(i3, j3), the first two not parallel, pass through one point iff
    sum_{r=1}^{6} sin(pi m_r / n) = 0,
    (m_1, ..., m_6) = (s3 - s2 +- d1, s1 - s3 +- d2, s2 - s1 +- d3),  s_r = i_r + j_r,  d_r = i_r - j_r
(Paper I, Section 2). With x = exp(pi i / n) the sum is (x^m - x^-m)/(2i) summed over r, so the test is
whether sum_r (x^{m_r} - x^{-m_r}) is divisible by the cyclotomic polynomial Phi_{2n}; this is done in
integer arithmetic. Floating point is used to group nearby candidate points along a line. The exact test then separates
all distinct points in each group. This is an independent enumeration-based check of the formulas;
the all-n proof is the polytope computation and formalization.

Every line is a rotation of a line L(0, j) with 1 <= j <= n/2. Each point P on k_P lines is counted with
weight 1/k_P on each of its lines, and the representative line L(0, j) stands for its rotation orbit
(n lines, or n/2 lines if j = n/2).
"""
from __future__ import annotations

import cmath
import math
from collections import Counter
from fractions import Fraction
from functools import lru_cache


@lru_cache(maxsize=None)
def cyclotomic(m: int) -> tuple[int, ...]:
    """Coefficients of Phi_m, lowest degree first."""
    num = [-1] + [0] * (m - 1) + [1]  # x^m - 1
    for d in range(1, m):
        if m % d == 0:
            num = _divide(num, list(cyclotomic(d)))
    return tuple(num)


def _divide(a: list[int], b: list[int]) -> list[int]:
    """Exact division of integer polynomials (b monic)."""
    a = a[:]
    q = [0] * (len(a) - len(b) + 1)
    for i in range(len(q) - 1, -1, -1):
        c = a[i + len(b) - 1]
        q[i] = c
        if c:
            for j, bj in enumerate(b):
                a[i + j] -= c * bj
    assert not any(a), "inexact division"
    return q


def is_zero_mod_cyclotomic(coeffs: list[int], m: int) -> bool:
    """Is the polynomial with these coefficients (degree < m) divisible by Phi_m?"""
    phi = cyclotomic(m)
    deg = len(phi) - 1
    a = coeffs[:]
    for i in range(len(a) - 1, deg - 1, -1):
        c = a[i]
        if c:
            for j in range(deg + 1):
                a[i - deg + j] -= c * phi[j]
    return not any(a[:deg])


@lru_cache(maxsize=4)
def _packed_powers(m: int) -> tuple[int, ...]:
    """x^k mod Phi_m for 0 <= k < m, each packed into one integer: the coefficient vector (c_0, ..., c_{deg-1})
    becomes sum c_i B^i with B = 2^W. The packing is injective on vectors with |c_i| < B/2 (signed base-B digits),
    and W is chosen so that a sum of 12 such vectors stays in that range, so a sum of 12 packed powers is 0
    exactly when the corresponding sum of powers is divisible by Phi_m."""
    phi = cyclotomic(m)
    deg = len(phi) - 1
    vecs, v = [], [1] + [0] * (deg - 1)
    for _ in range(m):
        vecs.append(v)
        top, v = v[-1], [0] + v[:-1]
        if top:
            v = [a - top * b for a, b in zip(v, phi)]
    bound = 12 * max(abs(c) for vec in vecs for c in vec)
    W = bound.bit_length() + 2
    return tuple(sum(c << (W * i) for i, c in enumerate(vec)) for vec in vecs)


def concurrent(l1, l2, l3, n: int) -> bool:
    """Exact test: do the lines l1, l2, l3 (l1, l2 not parallel) pass through one point?"""
    (i1, j1), (i2, j2), (i3, j3) = l1, l2, l3
    s1, s2, s3 = i1 + j1, i2 + j2, i3 + j3
    d1, d2, d3 = i1 - j1, i2 - j2, i3 - j3
    pw, m2 = _packed_powers(2 * n), 2 * n
    total = 0
    for m in (s3 - s2 + d1, s3 - s2 - d1, s1 - s3 + d2, s1 - s3 - d2, s2 - s1 + d3, s2 - s1 - d3):
        total += pw[m % m2] - pw[-m % m2]
    return total == 0


def concurrent_slow(l1, l2, l3, n: int) -> bool:
    """The same test by direct reduction modulo Phi_{2n} (used to check `concurrent`)."""
    (i1, j1), (i2, j2), (i3, j3) = l1, l2, l3
    s1, s2, s3 = i1 + j1, i2 + j2, i3 + j3
    d1, d2, d3 = i1 - j1, i2 - j2, i3 - j3
    coeffs = [0] * (2 * n)
    for m in (s3 - s2 + d1, s3 - s2 - d1, s1 - s3 + d2, s1 - s3 - d2, s2 - s1 + d3, s2 - s1 - d3):
        coeffs[m % (2 * n)] += 1
        coeffs[-m % (2 * n)] -= 1
    return is_zero_mod_cyclotomic(coeffs, 2 * n)


def crosses(l1, l2) -> bool:
    """Do the chords l1, l2 (four distinct endpoints) cross inside the circle?"""
    a, b = sorted(l1)
    inside = lambda x: a < x < b
    return inside(l2[0]) != inside(l2[1])


def census(n: int) -> dict:
    """Counter {(kind, k): number of points}, kind in {'vertex', 'in', 'out'}, k = number of lines."""
    v = [cmath.exp(2j * math.pi * k / n) for k in range(n)]
    lines = [(i, j) for i in range(n) for j in range(i + 1, n)]
    weight = Counter()
    for j0 in range(1, n // 2 + 1):
        l1 = (0, j0)
        A, B = v[0], v[j0]
        cands = []
        for l in lines:
            if len({0, j0, *l}) < 4 or (l[0] + l[1] - j0) % n == 0:
                continue  # shares a vertex, or parallel
            C, D = v[l[0]], v[l[1]]
            r, s = B - A, D - C
            den = r.real * s.imag - r.imag * s.real
            w = C - A
            t = (w.real * s.imag - w.imag * s.real) / den
            cands.append((t, l))
        cands.sort()
        orbit = n if 2 * j0 < n else n // 2
        k = 0
        while k < len(cands):
            m = k + 1
            while m < len(cands) and cands[m][0] - cands[m - 1][0] <= 1e-6 * (1 + abs(cands[m][0])):
                m += 1
            classes: list[list] = []
            for _, l in cands[k:m]:
                for cl in classes:
                    if concurrent(l1, cl[0], l, n):
                        cl.append(l)
                        break
                else:
                    classes.append([l])
            for cl in classes:
                kp = len(cl) + 1
                kind = "in" if crosses(l1, cl[0]) else "out"
                weight[(kind, kp)] += Fraction(orbit, kp)
            k = m
    out = Counter()
    for key, w in weight.items():
        assert w.denominator == 1, (n, key, w)
        out[key] = int(w)
    out[("vertex", n - 1)] = n
    return out


def totals(c: dict, n: int) -> dict:
    V = sum(c.values())
    X = sum(v for (kind, _), v in c.items() if kind == "out")
    E = sum(k * v for (_, k), v in c.items()) - n * (n - 1) // 2
    return {"V": V, "X": X, "E": E, "F": E - V + 1,
            "x": {k: v for (kind, k), v in sorted(c.items()) if kind == "out"}}
