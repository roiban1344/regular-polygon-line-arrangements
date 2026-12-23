"""外部の点を通る k 本の直線の「弧の列」とその族（P–R §5 の外部版）。

外部の点 P を通る k 本の直線は円と 2k 点で交わる。P での反転（向きを逆にする対合）が a_i ↔ b_i を入れ替えるので、
円周上の順は a_1 < a_2 < ... < a_k < b_k < ... < b_1（入れ子型, nested）。連続する点の間の弧（単位 2π/n）を
g_1, ..., g_{2k}（g_{2k} は b_1 → a_1）とする。g_i ≥ 1, Σ g_i = n。

k = 3 のとき、a_1 = 0 として cla.numeric の m_j（3 直線の共点判定量の引数）は g_1..g_5 の整数係数 1 次式:
  m = (−g1−g3−2g4−g5, g1+2g2+g3+g5, −g1−2g2−g3+g5, −g1+g3+2g4+g5, g1−g3−g5, g1+g3−g5)
  （ms() を単位ベクトルで評価して得た。check_M3 で検算）
共点 ⇔ Σ sin(π m_j/n) = 0 ⇔ α_j = m_j/n − 1/2 の多重集合が (★) の解（cla.classify の族のどれか）。

「片（piece）」: 正規化した弧 G = g/n ∈ Δ = {G_i > 0, Σ_{i≤5} G_i < 1} の中で、有理数の 1 次方程式 A G = h で
切り出される相対開な有理多面体。k = 3 の許される列の全体は有限個の片の和集合（族 × 割り当て × 符号 × 2 の倍数）。
"""
from __future__ import annotations

from fractions import Fraction as Fr
from itertools import permutations, product

import numpy as np

# k = 3 の m_j の係数（g1..g5）
M3 = [
    (-1, 0, -1, -2, -1),
    (1, 2, 1, 0, 1),
    (-1, -2, -1, 0, 1),
    (-1, 0, 1, 2, 1),
    (1, 0, -1, 0, -1),
    (1, 0, 1, 0, -1),
]


def check_M3(n=30, trials=200, seed=1):
    """M3 の検算: ランダムな入れ子の 3 直線で cla.exact.ms と一致するか（符号・順序を含めて多重集合として）。"""
    from cla.exact import ms
    rng = np.random.default_rng(seed)
    for _ in range(trials):
        cuts = np.sort(rng.choice(np.arange(1, n), 5, replace=False))
        g = np.diff(np.concatenate([[0], cuts, [n]]))
        a1, a2, a3 = 0, g[0], g[0] + g[1]
        b3 = a3 + g[2]; b2 = b3 + g[3]; b1 = b2 + g[4]
        m_exact = ms(a1, b1, a2, b2, a3, b3)
        m_form = tuple(sum(c * x for c, x in zip(row, g[:5])) for row in M3)
        assert tuple(m_exact) == m_form, (g, m_exact, m_form)
    return True


def _rref_rational(rows):
    """有理数行列（リストのリスト）の RREF。"""
    A = [list(map(Fr, r)) for r in rows]
    m = len(A)
    ncol = len(A[0]) if m else 0
    piv = []
    r = 0
    for c in range(ncol - 1):  # 最後の列は右辺
        p = None
        for i in range(r, m):
            if A[i][c] != 0:
                p = i
                break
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
    # 矛盾（0 = 非零）
    for i in range(r, m):
        if A[i][-1] != 0:
            return None
    return tuple(tuple(row) for row in A[:r])


def _rows_for_assignment(forms_sigma, signs, M):
    """族の 1 次式 forms_sigma[j] = (block, c) を m-form M[j] に割り当て、符号 signs[j] のときの合同式
    a·G ≡ r (mod 2) の列を返す（パラメータ Y_b は消去済み）。不可能なら None。"""
    half = Fr(1, 2)
    rows = []
    first = {}
    for j, ((b, c), s) in enumerate(zip(forms_sigma, signs)):
        if b is None:
            rows.append((tuple(M[j]), half + s * c))
        elif b not in first:
            first[b] = j
        else:
            j0 = first[b]
            s0 = signs[j0]
            c0 = forms_sigma[j0][1]
            a = tuple(x - s * s0 * y for x, y in zip(M[j], M[j0]))
            r = half - s * s0 * half - s * c0 + s * c
            rows.append((a, r))
    out = []
    for a, r in rows:
        r = r - 2 * (r.numerator // (2 * r.denominator))  # [0,2)
        if all(x == 0 for x in a):
            if r != 0:
                return None
            continue
        out.append((a, r))
    return tuple(sorted(set(out)))


def _shifts(a, r):
    """a·G = r + 2k となる k の候補（G ∈ 開単体 Δ では a·G ∈ (min(0,min a), max(0,max a))）。"""
    lo = min(0, min(a))
    hi = max(0, max(a))
    ks = []
    k = -((r - lo) // 2) - 2
    while r + 2 * k < hi:
        if lo < r + 2 * k:
            ks.append(r + 2 * k)
        k += 1
    return ks


def _feasible(eqs, dim):
    """開単体 Δ と {A G = h} の交わりが空でないか（浮動小数の LP, 余裕 ε を最大化）。"""
    from scipy.optimize import linprog
    # 変数 G (dim), eps
    c = np.zeros(dim + 1); c[-1] = -1
    A_ub = []
    b_ub = []
    for i in range(dim):
        row = np.zeros(dim + 1); row[i] = -1; row[-1] = 1
        A_ub.append(row); b_ub.append(0)
    row = np.ones(dim + 1); row[-1] = 1
    A_ub.append(row); b_ub.append(1)
    A_eq = [list(map(float, e[:-1])) + [0.0] for e in eqs] if eqs else None
    b_eq = [float(e[-1]) for e in eqs] if eqs else None
    res = linprog(c, A_ub=np.array(A_ub), b_ub=b_ub, A_eq=A_eq, b_eq=b_eq, bounds=[(None, None)] * dim + [(None, 1)])
    return res.status == 0 and -res.fun > 1e-9


def pieces3(fams=None, verbose=False):
    """k = 3 の外部の列の片をすべて作る。戻り値: {RREF（右辺つきの方程式のタプル）: 由来の説明}。"""
    from cla.classify import families, canon_family
    if fams is None:
        seen = {}
        for desc, forms in families():
            k = canon_family(forms)
            if k not in seen:
                seen[k] = (desc, forms)
        fams = list(seen.values())
    systems = {}
    for desc, forms in fams:
        for perm in set(permutations(range(6))):
            fs = tuple(forms[p] for p in perm)
            for signs in product((1, -1), repeat=6):
                rows = _rows_for_assignment(fs, signs, M3)
                if rows is None:
                    continue
                systems.setdefault(rows, desc)
    if verbose:
        print("distinct congruence systems", len(systems))
    out = {}
    for rows, desc in systems.items():
        choices = [_shifts(a, r) for a, r in rows]
        for vals in product(*choices):
            eqs = [list(a) + [v] for (a, r), v in zip(rows, vals)]
            R = _rref_rational(eqs) if eqs else ()
            if R is None:
                continue
            if R in out:
                continue
            if not _feasible(R, 5):
                continue
            out[R] = desc
    return out


def lattice_points(R, n, dim=5):
    """片 R（RREF の方程式, 正規化座標 G）の n 倍の格子点 g ∈ Z^dim, g_i ≥ 1, Σ g_i ≤ n − 1 を列挙。
    ピボットでない変数を自由変数として走査する（片の次元は小さい）。"""
    piv = []
    for row in R:
        for c in range(dim):
            if row[c] != 0:
                piv.append(c)
                break
    free = [c for c in range(dim) if c not in piv]
    pts = []
    # 自由変数の範囲は 1..n-1
    import itertools
    for fv in itertools.product(range(1, n), repeat=len(free)):
        if sum(fv) > n - 1:
            continue
        g = [None] * dim
        for c, v in zip(free, fv):
            g[c] = Fr(v)
        ok = True
        for row, c in zip(R, piv):
            val = row[-1] * n - sum(row[cc] * g[cc] for cc in free)
            if val.denominator != 1 or val < 1:
                ok = False
                break
            g[c] = val
        if not ok:
            continue
        if sum(g) > n - 1:
            continue
        pts.append(tuple(int(x) for x in g))
    return pts
