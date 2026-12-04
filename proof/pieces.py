"""Pieces (the open polytopes of Paper I): the arc lists of concurrent lines, Sections 5 and 6 (Theorems 6.2 and 6.4).

A k-list is the list of arcs g_1, ..., g_2k between consecutive endpoints of k lines through an exterior point,
in the nested order a_1, ..., a_k, b_k, ..., b_1 (counted in edges of the n-gon, so sum g = n). Normalized
arcs G = g/n lie in the open simplex; we use the reduced coordinates G_1, ..., G_{2k-1} (the last arc is
1 - sum). A "piece" is a flat (rational affine subspace) intersected with the open simplex.

k = 3. With a_1 = 0, a_2 = g1, a_3 = g1 + g2, b_3 = a_3 + g3, b_2 = b_3 + g4, b_1 = b_2 + g5, the six numbers
m_r of Section 2 for the lines l_1 = (a_1, b_1), l_2 = (a_2, b_2), l_3 = (a_3, b_3) are x_r = m_r / n = M3 · G,
and sum x_r = 0. Concurrency is sum sin(pi x_r) = 0, that is, the alpha_r = x_r - 1/2 (up to sign and 2Z)
form a solution of (2.4). For each family, each assignment of its six forms to the six positions and each choice
of signs, x_r = 1/2 + s_r alpha_r (mod 2). On the open simplex, x_r ranges over the open interval
(LO_r, HI_r) given by the signs of the coefficients of M3, so each congruence has at most finitely many lifts,
and G is recovered from x by the inverse of M3 on {sum x = 0}.
"""
from __future__ import annotations

from collections import defaultdict
from fractions import Fraction as Fr
from itertools import permutations, product

from polytopes import flat_from_point_dirs, nonempty_open, param, point_eqs, rref

M3 = [
    (-1, 0, -1, -2, -1),
    (1, 2, 1, 0, 1),
    (-1, -2, -1, 0, 1),
    (-1, 0, 1, 2, 1),
    (1, 0, -1, 0, -1),
    (1, 0, 1, 0, -1),
]
LO = [min(0, min(r)) for r in M3]
HI = [max(0, max(r)) for r in M3]
HALF = Fr(1, 2)


def check_M3(n: int = 30) -> bool:
    """M3 agrees with the definition of m_r in Section 2 for every nested triple of lines of the n-gon."""
    for g in product(range(1, n), repeat=5):
        if sum(g) >= n:
            continue
        a1, a2, a3 = 0, g[0], g[0] + g[1]
        b3 = a3 + g[2]
        b2, b1 = b3 + g[3], b3 + g[3] + g[4]
        (i1, j1), (i2, j2), (i3, j3) = (a1, b1), (a2, b2), (a3, b3)
        s1, s2, s3, d1, d2, d3 = i1 + j1, i2 + j2, i3 + j3, i1 - j1, i2 - j2, i3 - j3
        m = (s3 - s2 + d1, s3 - s2 - d1, s1 - s3 + d2, s1 - s3 - d2, s2 - s1 + d3, s2 - s1 - d3)
        if m != tuple(sum(c * x for c, x in zip(row, g)) for row in M3):
            return False
    return True


def Minv(x):
    """G from x = M3 G (on sum x = 0)."""
    x1, x2, x3, x4, x5, x6 = x
    G1 = -(x1 + x4) / 2
    G5 = (x2 + x3) / 2
    G3 = (x6 - x5) / 2
    G2 = ((x2 - x3) / 2 - G1 - G3) / 2
    G4 = ((x4 - x1) / 2 - G3 - G5) / 2
    return (G1, G2, G3, G4, G5)


def mod2(q: Fr) -> Fr:
    return q - 2 * (q.numerator // (2 * q.denominator))


def lifts(v: Fr, j: int):
    v = mod2(v)
    return [v + 2 * k for k in range(-3, 3) if LO[j] < v + 2 * k < HI[j]]


def in_open_simplex(G) -> bool:
    return all(g > 0 for g in G) and sum(G) < 1


def rigid_points(alphas):
    """Points G from a family without parameters."""
    pts, seen = set(), set()
    for perm in permutations(range(6)):
        for signs in product((1, -1), repeat=6):
            key = tuple(mod2(HALF + s * alphas[p]) for s, p in zip(signs, perm))
            if key in seen:
                continue
            seen.add(key)
            for xs in product(*(lifts(v, j) for j, v in enumerate(key))):
                if sum(xs) == 0:
                    G = Minv(xs)
                    if in_open_simplex(G):
                        pts.add(G)
    return pts


def param_flats(forms):
    """Flats (as equations in G) from a family with parameters. In each block of forms sharing a parameter,
    the x of its first position is a free variable t_b; the other positions are x_j = s_j s_j0 t_b + const."""
    flats, seen = set(), set()
    for perm in permutations(range(6)):
        fs = tuple(forms[p] for p in perm)
        for signs in product((1, -1), repeat=6):
            first = {}
            for j, (b, c) in enumerate(fs):
                if b is not None and b not in first:
                    first[b] = j
            const, coef = [], []
            for j, (b, c) in enumerate(fs):
                s = signs[j]
                if b is None:
                    const.append(mod2(HALF + s * c)); coef.append(None)
                elif first[b] == j:
                    const.append(Fr(0)); coef.append((b, 1))
                else:
                    j0 = first[b]
                    s0, c0 = signs[j0], fs[j0][1]
                    # x_j0 = 1/2 + s0 (Y + c0) = t_b, so x_j = 1/2 + s (Y + c) = s s0 t_b + 1/2 - s s0/2 + s (c - c0)
                    const.append(mod2(HALF - s * s0 * HALF + s * (c - c0))); coef.append((b, s * s0))
            key = (tuple(const), tuple(coef))
            if key in seen:
                continue
            seen.add(key)
            blocks = sorted(first)
            choices = []
            for j in range(6):
                if coef[j] is None:
                    choices.append(lifts(const[j], j))
                elif first[coef[j][0]] == j:
                    choices.append([None])
                else:
                    b, sg = coef[j]
                    j0 = first[b]
                    lo = LO[j] - max(sg * LO[j0], sg * HI[j0])
                    hi = HI[j] - min(sg * LO[j0], sg * HI[j0])
                    choices.append([const[j] + 2 * k for k in range(-4, 5) if lo < const[j] + 2 * k < hi])
            for lv in product(*choices):
                x0 = []
                U = {b: [Fr(0)] * 6 for b in blocks}
                for j in range(6):
                    if coef[j] is None:
                        x0.append(lv[j])
                    elif first[coef[j][0]] == j:
                        x0.append(Fr(0)); U[coef[j][0]][j] = Fr(1)
                    else:
                        x0.append(lv[j]); U[coef[j][0]][j] = Fr(coef[j][1])
                S0 = sum(x0)
                Sb = {b: sum(U[b]) for b in blocks}
                nz = [b for b in blocks if Sb[b] != 0]
                if not nz:  # sum x = 0 does not involve the parameters
                    if S0 != 0:
                        continue
                    point, dirs = Minv(x0), [Minv(U[b]) for b in blocks]
                else:  # solve sum x = 0 for t_b0
                    b0 = nz[0]
                    point = Minv([x - S0 / Sb[b0] * u for x, u in zip(x0, U[b0])])
                    dirs = [Minv([u - Sb[b] / Sb[b0] * u0 for u, u0 in zip(U[b], U[b0])]) for b in blocks if b != b0]
                flats.add(flat_from_point_dirs(point, dirs, 5))
    return flats


def pieces3(families):
    """All pieces for k = 3, as equations in R^5 (points included as 0-dimensional flats)."""
    out = set()
    for desc, forms in families:
        if all(b is None for b, c in forms):
            out |= {point_eqs(G) for G in rigid_points([c for b, c in forms])}
        else:
            out |= {E for E in param_flats(forms) if nonempty_open(E, 5)}
    return out


# ---------- k >= 4 (Lemma 6.3) ----------

def positions(j: int):
    """Positions p_1, ..., p_2j as linear forms in the reduced coordinates G_1, ..., G_{2j-1}."""
    d = 2 * j - 1
    pos = [[0] * d]
    for t in range(d):
        v = list(pos[-1])
        v[t] += 1
        pos.append(v)
    return pos


def _a(j, i):
    return positions(j)[i - 1]


def _b(j, i):
    return positions(j)[2 * j - i]


def _diff(u, v):
    return [x - y for x, y in zip(u, v)]


def psi(j: int, i: int):
    """The 3-list of the lines l_1, l_2, l_i, as a linear map R^(2j-1) -> R^5."""
    a1, a2, ai, b1, b2, bi = _a(j, 1), _a(j, 2), _a(j, i), _b(j, 1), _b(j, 2), _b(j, i)
    return [_diff(a2, a1), _diff(ai, a2), _diff(bi, ai), _diff(b2, bi), _diff(b1, b2)]


def delta(j: int):
    """The (j-1)-list without the innermost line l_j, as a linear map R^(2j-1) -> R^(2j-3)."""
    pts = [_a(j, i) for i in range(1, j)] + [_b(j, i) for i in range(j - 1, 0, -1)]
    return [_diff(pts[t + 1], pts[t]) for t in range(len(pts) - 1)]


def pair_map(j: int):
    """The 2-list of the outer pair l_1, l_2 (reduced coordinates)."""
    a1, a2, b1, b2 = _a(j, 1), _a(j, 2), _b(j, 1), _b(j, 2)
    return [_diff(a2, a1), _diff(b2, a2), _diff(b1, b2)]


def pullback(E, M, d_src: int):
    return [[sum(Fr(row[t]) * M[t][c] for t in range(len(M))) for c in range(d_src)] + [Fr(row[-1])] for row in E]


def image_flat(E, d: int, M):
    P, D, _, _ = param(E, d)
    mP = [sum(Fr(M[t][c]) * P[c] for c in range(d)) for t in range(len(M))]
    mD = [[sum(Fr(M[t][c]) * v[c] for c in range(d)) for t in range(len(M))] for v in D]
    R = rref([row + [Fr(0)] for row in mD], len(M)) if mD else ()
    return flat_from_point_dirs(mP, [list(row[:-1]) for row in R] if R else [], len(M))


def parallel_eq(j: int):
    """H_j = {G_1 = G_{2j-1}}: the lines l_1 and l_2 are parallel."""
    d = 2 * j - 1
    row = [Fr(0)] * (d + 1)
    row[0], row[d - 1] = Fr(1), Fr(-1)
    return (tuple(row),)


def in_parallel(E, j: int) -> bool:
    return rref(list(E) + list(parallel_eq(j)), 2 * j - 1) == E


def next_pieces(prev, j: int, p3):
    """The pieces for j lines from those for j - 1 lines and for 3 lines (Lemma 6.3). Pieces inside H are not
    used: a configuration through a finite point has no parallel pair."""
    d = 2 * j - 1
    prev = [E for E in prev if not in_parallel(E, j - 1)]
    p3 = [E for E in p3 if not in_parallel(E, 3)]
    Dm, Pm = delta(j), psi(j, j)
    # The outer pair l_1, l_2 is shared by both lists; its image filters the candidate pairs.
    img_prev = [image_flat(E, 2 * j - 3, pair_map(j - 1)) for E in prev]
    img3 = [image_flat(E, 5, pair_map(3)) for E in p3]
    pt3, pos3 = defaultdict(list), []
    for k, I in enumerate(img3):
        if len(I) == 3:
            pt3[tuple(r[-1] for r in I)].append(k)
        else:
            pos3.append(k)
    out = set()
    for E, I in zip(prev, img_prev):
        if len(I) == 3:
            h = tuple(r[-1] for r in I)
            cands = list(pt3.get(h, [])) + [k for k in pos3
                                             if all(sum(r[c] * h[c] for c in range(3)) == r[-1] for r in img3[k])]
        else:
            cands = [k for k, I3 in enumerate(img3) if rref(list(I) + list(I3), 3) is not None]
        for k in cands:
            R = rref(pullback(E, Dm, d) + pullback(p3[k], Pm, d), d)
            if R is None or R in out:
                continue
            if nonempty_open(R, d) and not in_parallel(R, j):
                out.add(R)
    return list(out)
