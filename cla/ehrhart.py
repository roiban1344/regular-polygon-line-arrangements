"""相対開な有理多面体（平坦 ∩ 開単体）の和集合の格子点数を、Ehrhart 準多項式として厳密に求める。

片 W = F ∩ Δ（F は R^d の有理アフィン部分空間, Δ = {G_i > 0, Σ G_i < 1} ⊂ R^d）。
  - E_W(n) = #(nW ∩ Z^d) は n ≥ 1 で準多項式、周期は閉包の頂点の分母の lcm を割る（Ehrhart）。次数 ≤ dim W。
  - 和集合: 交わりで閉じた族 L を作り、c_W = 1 − Σ_{W' ⊋ W} c_{W'} とすると 1_{∪} = Σ_W c_W 1_W（各点 x について、
    x を含む集合はちょうど x を含む最小の W_x の上の集合なので、和が c_{W_x} + Σ_{W ⊋ W_x} c_W = 1）。

平坦は方程式 A G = b（RREF, 有理数）で表す。
"""
from __future__ import annotations

from fractions import Fraction as Fr
from math import lcm
from itertools import combinations, product

import numpy as np


# ---------- 平坦の表現 ----------

def rref(rows, ncols):
    """rows: [[a_1..a_ncols, b], ...]（Fraction）。RREF を返す。矛盾なら None。"""
    A = [list(r) for r in rows]
    m = len(A)
    piv = []
    r = 0
    for c in range(ncols):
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
        piv.append(c)
        r += 1
        if r == m:
            break
    for i in range(r, m):
        if A[i][-1] != 0:
            return None
    return tuple(tuple(row) for row in A[:r])


def flat_from_point_dirs(P, D, d):
    """点 P と方向 D（行）の平坦を方程式の RREF に。"""
    # 方向の直交補空間: x·D_i = 0 となる x の基底（有理数の零空間）
    Dm = [list(map(Fr, row)) for row in D]
    R = rref([row + [Fr(0)] for row in Dm], d) if Dm else ()
    piv = []
    for row in R:
        piv.append(next(c for c in range(d) if row[c] != 0))
    free = [c for c in range(d) if c not in piv]
    # 零空間の基底: 各 free 変数 f に対し x_f = 1, x_piv = −R[i][f]
    normals = []
    # 補空間 = 方向の張る空間の直交補 → 方程式 n·G = n·P
    # 方向空間 V の直交補 V^⊥ の基底を求める: V の基底行列 (RREF) の零空間
    for f in free:
        x = [Fr(0)] * d
        x[f] = Fr(1)
        for row, c in zip(R, piv):
            x[c] = -row[f]
        normals.append(x)
    # normals は V の零空間（V に直交するベクトルではなく、V の行の零空間 = V^⊥）
    eqs = [nrm + [sum(a * Fr(b) for a, b in zip(nrm, P))] for nrm in normals]
    return rref(eqs, d) if eqs else ()


def flat_dim(E, d):
    return d - len(E)


def intersect(E1, E2, d):
    if E1 is None or E2 is None:
        return None
    return rref(list(E1) + list(E2), d)


def param(E, d):
    """方程式 E の平坦のパラメータ表示 (P, D): G = P + Σ t_i D_i（D は自由変数の単位方向）。"""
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


def contains(E_big, E_small, d):
    """平坦 E_small ⊆ E_big か。"""
    return intersect(E_big, E_small, d) == E_small


# ---------- 単体との交わり ----------

def _constraints(d):
    """開単体 Δ ⊂ R^d: G_c > 0 (c < d), Σ G < 1。行 (a, b) で a·G < b の形（G_c > 0 は −G_c < 0）。"""
    cons = []
    for c in range(d):
        a = [Fr(0)] * d
        a[c] = Fr(-1)
        cons.append((a, Fr(0)))
    cons.append(([Fr(1)] * d, Fr(1)))
    return cons


def vertices(E, d):
    """閉包 cl(F ∩ Δ) の頂点（有理数）。F ∩ Δ が空なら []."""
    P, D, piv, free = param(E, d)
    k = len(D)
    cons = _constraints(d)
    # t 空間の制約: a·(P + Σ t D) ≤ b  →  (a·D_i) t_i ≤ b − a·P
    T = [([sum(a[c] * Dv[c] for c in range(d)) for Dv in D], b - sum(a[c] * P[c] for c in range(d))) for a, b in cons]
    verts = set()
    if k == 0:
        if all(sum(a[c] * P[c] for c in range(d)) <= b for a, b in cons):
            verts.add(tuple(P))
        return list(verts)
    for S in combinations(range(len(T)), k):
        M = [list(T[i][0]) + [T[i][1]] for i in S]
        R = rref(M, k)
        if R is None or len(R) < k:
            continue
        t = [row[-1] for row in R]
        if all(sum(ai * ti for ai, ti in zip(a, t)) <= b for a, b in T):
            G = tuple(P[c] + sum(t[i] * D[i][c] for i in range(k)) for c in range(d))
            verts.add(G)
    return list(verts)


def nonempty_open(E, d):
    """F ∩ Δ（開）が空でないか: 頂点の重心が開単体の内部にあるか（凸性より、相対内部が Δ の内部と交わる ⇔ 重心が内部）。"""
    V = vertices(E, d)
    if not V:
        return False
    g = [sum(v[c] for v in V) / len(V) for c in range(d)]
    return all(x > 0 for x in g) and sum(g) < 1


def period(E, d):
    V = vertices(E, d)
    p = 1
    for v in V:
        for x in v:
            p = lcm(p, x.denominator)
    return p


# ---------- 格子点の数え上げ ----------

def count_points(E, d, n):
    """#(n·(F ∩ Δ) ∩ Z^d)。自由変数を走査（次元 ≤ 3 を想定）。"""
    P, D, piv, free = param(E, d)
    k = len(free)
    den = 1
    for row in E:
        for x in row:
            den = lcm(den, x.denominator)
    if k == 0:
        g = [x * n for x in P]
        return int(all(x.denominator == 1 and x >= 1 for x in g) and sum(g) <= n - 1)
    # g_free = 整数 1..n−1, g_piv = n P_piv + Σ g_free * D_free
    Pn = np.array([int(x * n * den) if (x * n * den).denominator == 1 else 0 for x in P], dtype=object)
    Pn = np.array([int(x * n * den) for x in P], dtype=np.int64) if all((x * n * den).denominator == 1 for x in P) else None
    if Pn is None:
        # 一般の場合（den が P の分母を吸収しないことはない: den は E の全係数の lcm）
        raise RuntimeError("unexpected")
    Dn = np.array([[int(x * den) for x in v] for v in D], dtype=np.int64)
    grids = np.meshgrid(*[np.arange(1, n, dtype=np.int64)] * k, indexing="ij")
    Tm = np.stack([gr.ravel() for gr in grids], axis=1)
    Tm = Tm[Tm.sum(axis=1) <= n - 1]
    g = Pn[None, :] + Tm @ Dn
    ok = np.all(g % den == 0, axis=1)
    g = g[ok] // den
    ok = np.all(g >= 1, axis=1) & (g.sum(axis=1) <= n - 1)
    return int(ok.sum())


class QP:
    """準多項式: 周期 p、剰余 r ごとの多項式（係数リスト, 低次から）。"""

    def __init__(self, p, polys):
        self.p = p
        self.polys = polys  # dict r -> [c0, c1, ...]

    def __call__(self, n):
        c = self.polys[n % self.p]
        return sum(ci * n**i for i, ci in enumerate(c))

    def lift(self, P):
        assert P % self.p == 0
        return QP(P, {r: self.polys[r % self.p] for r in range(P)})

    def __add__(self, other):
        P = lcm(self.p, other.p)
        a, b = self.lift(P), other.lift(P)
        out = {}
        for r in range(P):
            x, y = a.polys[r], b.polys[r]
            L = max(len(x), len(y))
            out[r] = [(x[i] if i < len(x) else 0) + (y[i] if i < len(y) else 0) for i in range(L)]
        return QP(P, out)

    def scale(self, c):
        return QP(self.p, {r: [c * x for x in v] for r, v in self.polys.items()})


def _interp(xs, ys):
    """多項式補間（有理数, 低次から係数）。"""
    import sympy as sp
    t = sp.symbols("t")
    poly = sp.interpolate(list(zip(xs, ys)), t) if len(xs) > 1 else sp.Integer(ys[0])
    poly = sp.Poly(sp.expand(poly), t)
    co = poly.all_coeffs()[::-1]
    return [Fr(int(sp.fraction(c)[0]), int(sp.fraction(c)[1])) for c in co]


def ehrhart(E, d):
    """片 F ∩ Δ の Ehrhart 準多項式（n ≥ 1）。各剰余類で dim+1 点を補間し、さらに 1 点で検算。"""
    k = d - len(E)
    p = period(E, d)
    if k == 0:
        V = vertices(E, d)
        inside = nonempty_open(E, d)
        return QP(p, {r: [Fr(1) if (r == 0 and inside) else Fr(0)] for r in range(p)})
    polys = {}
    for r in range(p):
        ns = [r + p * i for i in range(k + 2) if r + p * i >= 1]
        while len(ns) < k + 2:
            ns.append(ns[-1] + p)
        ys = [count_points(E, d, n) for n in ns]
        co = _interp(ns[:k + 1], ys[:k + 1])
        chk = sum(c * ns[-1] ** i for i, c in enumerate(co))
        assert chk == ys[-1], ("Ehrhart check failed", E, r, ns, ys)
        polys[r] = co
    return QP(p, polys)


# ---------- 和集合 ----------

def closure_under_intersection(sets, d, verbose=False):
    """sets: 方程式（RREF）のリスト（開単体と空でなく交わるもの）。交わりで閉じた族を返す。"""
    S = set(sets)
    frontier = list(S)
    allv = list(S)
    while frontier:
        new = []
        for A in frontier:
            for B in allv:
                if A == B:
                    continue
                C = intersect(A, B, d)
                if C is None or C in S:
                    continue
                if not nonempty_open(C, d):
                    continue
                S.add(C)
                new.append(C)
        allv = list(S)
        frontier = new
        if verbose:
            print("closure size", len(S), "new", len(new), flush=True)
    return list(S)


def mobius_coeffs(L, d):
    """c_W = 1 − Σ_{W' ⊋ W} c_{W'}（包含は平坦の包含 = 開単体との交わりの包含）。"""
    order = sorted(L, key=lambda E: -(d - len(E)))  # 次元の大きい順
    c = {}
    for W in order:
        s = 0
        for W2 in c:
            if W2 != W and len(W2) <= len(W) and contains(W2, W, d):
                s += c[W2]
        c[W] = 1 - s
    return c


def union_count_qp(sets, d, verbose=False):
    L = closure_under_intersection(sets, d, verbose)
    c = mobius_coeffs(L, d)
    total = QP(1, {0: [Fr(0)]})
    for W, cw in c.items():
        if cw == 0:
            continue
        total = total + ehrhart(W, d).scale(cw)
    return total, L, c


def point_in_flat(p, E):
    return all(sum(row[c] * p[c] for c in range(len(p))) == row[-1] for row in E)


def union_count_with_points(pos_sets, points, d, verbose=False):
    """正次元の片（方程式）と点（有理数のタプル）の和集合の格子点数の準多項式。
    正次元の片を交わりで閉じ（新しく出る点も含む）、点は最小元として c_p = 1 − Σ_{W ∋ p} c_W。"""
    L = closure_under_intersection(pos_sets, d, verbose)
    pos = [W for W in L if d - len(W) > 0]
    pts_from_L = {tuple(row[-1] for row in W): W for W in L if d - len(W) == 0}
    c = mobius_coeffs(pos, d)
    total = QP(1, {0: [Fr(0)]})
    for W, cw in c.items():
        if cw:
            total = total + ehrhart(W, d).scale(cw)
    allpts = set(pts_from_L) | {tuple(p) for p in points}
    pt_terms = {}
    for p in allpts:
        if not (all(x > 0 for x in p) and sum(p) < 1):
            continue
        s = sum(cw for W, cw in c.items() if cw and point_in_flat(p, W))
        cp = 1 - s
        if cp:
            den = 1
            for x in p:
                den = lcm(den, x.denominator)
            pt_terms[den] = pt_terms.get(den, 0) + cp
    for den, cp in pt_terms.items():
        total = total + QP(den, {r: [Fr(cp) if r == 0 else Fr(0)] for r in range(den)})
    return total, pos, c, pt_terms
