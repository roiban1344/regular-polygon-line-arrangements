"""k = 3 の外部の「弧の列」の片を (★) の族から作る（効率版）。

記法は cla.lists: 入れ子の 3 直線、弧 g_1..g_6、G = g/n ∈ Δ（開単体, G_1..G_5 > 0, Σ < 1）。
x_j = m_j/n = (M3·G)_j。Σ x_j = 0。逆写像（Σ x = 0 の上で）:
  G1 = −(x1+x4)/2, G5 = (x2+x3)/2, G3 = (x6−x5)/2, G2 = ((x2−x3)/2 − G1 − G3)/2, G4 = ((x4−x1)/2 − G3 − G5)/2.
Δ 上で x_j の取りうる範囲は開区間 (LO_j, HI_j)（M3 の行の係数の min(0,·), max(0,·)）。長さ ≤ 3 なので
x_j ≡ v (mod 2) の持ち上げは高々 2 個。

族の 1 次式 α = Y_b + c（または定数 c）を、各スロット j に全単射 σ と符号 s_j で x_j ≡ 1/2 + s_j α_{σ(j)} (mod 2) と割り当てる。
  固定された族: x は有限個 → G は点。
  パラメータつき: ブロックごとに最初のスロットの x を自由変数 t_b にとると、他のスロットは x_j = s_j s_{j_b} t_b + 定数 + 2k_j。
  Σ x = 0 は t の 1 次方程式。G は t の 1 次式 → 平坦（flat）。
結果の片 = 平坦 ∩ Δ（相対開な有理多面体）。
"""
from __future__ import annotations

from collections import defaultdict
from fractions import Fraction as Fr
from itertools import permutations, product

import numpy as np

from cla.lists import M3

LO = [min(0, min(r)) for r in M3]
HI = [max(0, max(r)) for r in M3]
HALF = Fr(1, 2)


def Minv(x):
    x1, x2, x3, x4, x5, x6 = x
    G1 = -(x1 + x4) / 2
    G5 = (x2 + x3) / 2
    G3 = (x6 - x5) / 2
    G2 = ((x2 - x3) / 2 - G1 - G3) / 2
    G4 = ((x4 - x1) / 2 - G3 - G5) / 2
    return (G1, G2, G3, G4, G5)


def _mod2(q: Fr) -> Fr:
    return q - 2 * (q.numerator // (2 * q.denominator))


def lifts(v: Fr, j: int):
    """x_j ≡ v (mod 2) で LO_j < x_j < HI_j となる x_j。"""
    v = _mod2(v)
    out = []
    for k in range(-3, 3):
        x = v + 2 * k
        if LO[j] < x < HI[j]:
            out.append(x)
    return out


def in_open_simplex(G) -> bool:
    return all(g > 0 for g in G) and sum(G) < 1


def rigid_points(alphas):
    """固定された族（α の多重集合）から得られる G の点の集合。"""
    alphas = list(alphas)
    pts = set()
    seen_assign = set()
    for perm in permutations(range(6)):
        key0 = tuple(alphas[p] for p in perm)
        for signs in product((1, -1), repeat=6):
            key = tuple(_mod2(HALF + s * a) for s, a in zip(signs, key0))
            if key in seen_assign:
                continue
            seen_assign.add(key)
            choices = [lifts(v, j) for j, v in enumerate(key)]
            for xs in product(*choices):
                if sum(xs) != 0:
                    continue
                G = Minv(xs)
                if in_open_simplex(G):
                    pts.add(G)
    return pts


def _canon_flat(point, dirs):
    """平坦 point + span(dirs) の標準形: 方向の RREF と、ピボット座標を 0 にした点。"""
    D = [list(map(Fr, d)) for d in dirs]
    piv = []
    r = 0
    m = len(D)
    for c in range(5):
        p = next((i for i in range(r, m) if D[i][c] != 0), None)
        if p is None:
            continue
        D[r], D[p] = D[p], D[r]
        inv = 1 / D[r][c]
        D[r] = [x * inv for x in D[r]]
        for i in range(m):
            if i != r and D[i][c] != 0:
                f = D[i][c]
                D[i] = [x - f * y for x, y in zip(D[i], D[r])]
        piv.append(c)
        r += 1
    D = D[:r]
    P = list(map(Fr, point))
    for row, c in zip(D, piv):
        f = P[c]
        if f != 0:
            P = [x - f * y for x, y in zip(P, row)]
    return (tuple(tuple(row) for row in D), tuple(P))


def flat_feasible(flat) -> bool:
    """平坦と開単体 Δ が交わるか（LP: 余裕 ε を最大化）。"""
    from scipy.optimize import linprog
    D, P = flat
    d = len(D)
    if d == 0:
        return in_open_simplex(P)
    # 変数 t (d), eps.  G = P + Σ t_i D_i
    Pf = np.array([float(x) for x in P])
    Df = np.array([[float(x) for x in row] for row in D])  # d x 5
    A_ub = []
    b_ub = []
    for c in range(5):  # -G_c + eps <= 0
        A_ub.append(list(-Df[:, c]) + [1.0]); b_ub.append(Pf[c])
    A_ub.append(list(Df.sum(axis=1)) + [1.0]); b_ub.append(1 - Pf.sum())
    cost = [0.0] * d + [-1.0]
    res = linprog(cost, A_ub=A_ub, b_ub=b_ub, bounds=[(None, None)] * d + [(None, 1)])
    return res.status == 0 and -res.fun > 1e-12


def param_flats(forms):
    """パラメータつきの族から平坦の集合を作る。forms: 6 個の (block or None, c)。"""
    flats = set()
    seen = set()
    for perm in permutations(range(6)):
        fs = tuple(forms[p] for p in perm)
        for signs in product((1, -1), repeat=6):
            # ブロックの最初のスロット
            first = {}
            for j, (b, c) in enumerate(fs):
                if b is not None and b not in first:
                    first[b] = j
            # 定数部（mod 2）と、自由変数 t_b の係数
            const = []
            coef = []
            for j, (b, c) in enumerate(fs):
                s = signs[j]
                if b is None:
                    const.append(_mod2(HALF + s * c)); coef.append(None)
                elif first[b] == j:
                    const.append(Fr(0)); coef.append((b, 1))
                else:
                    j0 = first[b]
                    s0 = signs[j0]
                    c0 = fs[j0][1]
                    # x_j = 1/2 + s(Y + c), x_j0 = 1/2 + s0(Y + c0) = t_b  →  Y = s0(t_b − 1/2) − c0
                    # x_j = 1/2 + s(s0(t_b − 1/2) − c0 + c) = s s0 t_b + [1/2 − s s0/2 + s(c − c0)]
                    const.append(_mod2(HALF - s * s0 * HALF + s * (c - c0))); coef.append((b, s * s0))
            key = (tuple(const), tuple(coef))
            if key in seen:
                continue
            seen.add(key)
            blocks = sorted(first)
            # 持ち上げ: 定数スロットと非先頭スロットに 2k（先頭スロットは t_b が実数なので不要）
            lift_choices = []
            for j in range(6):
                if coef[j] is None:
                    lift_choices.append(lifts(const[j], j))
                elif first[coef[j][0]] == j:
                    lift_choices.append([None])
                else:
                    # x_j − σ t_b = const + 2k; x_j ∈ (LO,HI), t_b ∈ (LO_j0, HI_j0) → k の範囲
                    b, sg = coef[j]
                    j0 = first[b]
                    lo = LO[j] - max(sg * LO[j0], sg * HI[j0])
                    hi = HI[j] - min(sg * LO[j0], sg * HI[j0])
                    cands = []
                    for k in range(-4, 5):
                        v = const[j] + 2 * k
                        if lo < v < hi:
                            cands.append(v)
                    lift_choices.append(cands)
            for lv in product(*lift_choices):
                # x = x0 + Σ_b t_b u_b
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
                if not nz:
                    if S0 != 0:
                        continue
                    point = Minv(x0)
                    dirs = [Minv(U[b]) for b in blocks]
                else:
                    b0 = nz[0]
                    # t_b0 = −(S0 + Σ_{b≠b0} Sb t_b)/Sb0
                    xp = [x - S0 / Sb[b0] * u for x, u in zip(x0, U[b0])]
                    point = Minv(xp)
                    dirs = []
                    for b in blocks:
                        if b == b0:
                            continue
                        ub = [u - Sb[b] / Sb[b0] * u0 for u, u0 in zip(U[b], U[b0])]
                        dirs.append(Minv(ub))
                flats.add(_canon_flat(point, dirs))
    return flats


def all_pieces3(verbose=False):
    """(★) の全族から、Δ と交わる平坦（k=3 の片）と固定点を集める。戻り値 (flats: set, points: set)。"""
    from cla.classify import families, canon_family
    import time
    seen = {}
    for desc, forms in families():
        k = canon_family(forms)
        if k not in seen:
            seen[k] = (desc, forms)
    points = set()
    flats = set()
    t = time.time()
    for i, (k, (desc, forms)) in enumerate(seen.items()):
        if not k[1]:
            points |= rigid_points([c for b, c in forms])
        else:
            fl = param_flats(forms)
            flats |= {f for f in fl if flat_feasible(f)}
        if verbose and i % 10 == 0:
            print(i, len(seen), "points", len(points), "flats", len(flats), round(time.time() - t, 1), flush=True)
    return flats, points


def _lcm(a, b):
    from math import gcd
    return a * b // gcd(a, b)


def flat_lattice_points(flat, n):
    """平坦（標準形: 方向の RREF D, ピボット座標が 0 の点 P）の、レベル n の格子点 g（整数, g_i ≥ 1, Σ ≤ n−1）。
    ピボット座標 g_piv を 1..n−1 で走査し、他の座標を g = nP + Σ g_piv,i D_i で求める。numpy 配列 (m, 5) を返す。"""
    D, P = flat
    d = len(D)
    piv = [next(c for c in range(5) if row[c] != 0) for row in D]
    den = 1
    for x in P:
        den = _lcm(den, x.denominator)
    for row in D:
        for x in row:
            den = _lcm(den, x.denominator)
    Pn = np.array([int(x * n * den) if (x * n * den).denominator == 1 else None for x in P], dtype=object)
    if any(v is None for v in Pn):
        return np.zeros((0, 5), dtype=np.int64)
    Pn = np.array([int(v) for v in Pn], dtype=np.int64)
    Dn = np.array([[int(x * den) for x in row] for row in D], dtype=np.int64).reshape(d, 5)
    if d == 0:
        g = Pn.reshape(1, 5)
    else:
        grids = np.meshgrid(*[np.arange(1, n, dtype=np.int64)] * d, indexing="ij")
        T = np.stack([gr.ravel() for gr in grids], axis=1)  # (m, d)
        T = T[T.sum(axis=1) <= n - 1]
        g = Pn[None, :] + T @ Dn
    ok = np.all(g % den == 0, axis=1)
    g = g[ok] // den
    ok = np.all(g >= 1, axis=1) & (g.sum(axis=1) <= n - 1)
    return g[ok]


def _in_parallel(f):
    D, P = f
    vecs = [P] + [r for r in D]
    ok_pt = P[0] == P[4] and P[1] == P[3]
    ok_dir = all(r[0] == r[4] and r[1] == r[3] for r in D)
    return ok_pt and ok_dir


def lists3(flats, points, n, exclude_parallel=True):
    """レベル n の k=3 外部の列（g_1..g_5）の集合を numpy 配列で返す（重複なし）。"""
    chunks = []
    for f in flats:
        D, P = f
        # 平行の平坦 Π = {G1 = G5, G2 = G4}（3 次元）に含まれる平坦は列挙しない（平行は除くので不要。n^3 の列挙を避ける）
        if exclude_parallel and _in_parallel(f):
            continue
        g = flat_lattice_points(f, n)
        if len(g):
            chunks.append(g)
    for p in points:
        g = [x * n for x in p]
        if all(x.denominator == 1 for x in g):
            g = np.array([[int(x) for x in g]], dtype=np.int64)
            if np.all(g >= 1) and g.sum() <= n - 1:
                chunks.append(g)
    if not chunks:
        return np.zeros((0, 5), dtype=np.int64)
    G = np.unique(np.concatenate(chunks), axis=0)
    if exclude_parallel:
        G = G[~((G[:, 0] == G[:, 4]) & (G[:, 1] == G[:, 3]))]
    return G


def exact_multiplicities(G, n):
    """k=3 の外部の列（平行を除く, 配列 G (m,5)）から、外部の k 重点の個数 x_k（k ≥ 3）を厳密に求める。

    各 3-列（弧 g1..g6）から 3 組の直線対の 2-列（4 個の弧）を作る:
      (ℓ1,ℓ2): (g1, g2+g3+g4, g5, g6), (ℓ1,ℓ3): (g1+g2, g3, g4+g5, g6), (ℓ2,ℓ3): (g2, g3, g4, g5+g6+g1)。
    2-列 (h1,h2,h3,h4) と (h3,h4,h1,h2) は同じ対（始点の取り方が 2 通り）なので小さい方を標準形にする。
    3 本の組は列として 2 回（始点 a1 と b3）現れるので、対 {L,L'} の出現回数 = 2(k−2)。
    回転の軌道はどれも大きさ n なので x_k = n · #{標準形の 2-列で出現回数 2(k−2)} / C(k,2)。"""
    from math import comb
    if len(G) == 0:
        return {}
    g = G.astype(np.int64)
    g6 = n - g.sum(axis=1)
    g1, g2, g3, g4, g5 = (g[:, i] for i in range(5))
    pairs = [
        np.stack([g1, g2 + g3 + g4, g5, g6], axis=1),
        np.stack([g1 + g2, g3, g4 + g5, g6], axis=1),
        np.stack([g2, g3, g4, g5 + g6 + g1], axis=1),
    ]
    P = np.concatenate(pairs)
    S = np.concatenate([P[:, 2:], P[:, :2]], axis=1)
    code = lambda A: ((A[:, 0] * n + A[:, 1]) * n + A[:, 2]) * n + A[:, 3]
    c1, c2 = code(P), code(S)
    c = np.minimum(c1, c2)
    _, counts = np.unique(c, return_counts=True)
    out = {}
    for cnt, num in zip(*np.unique(counts, return_counts=True)):
        assert cnt % 2 == 0, cnt
        k = cnt // 2 + 2
        tot = n * int(num)
        assert tot % comb(k, 2) == 0, (k, tot)
        out[k] = tot // comb(k, 2)
    return out
