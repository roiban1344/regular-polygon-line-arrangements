"""外部の点を通る j 本（j ≥ 4）の直線の列とその片。

j-列: 弧 g_1..g_{2j}（正規化 G, Σ = 1）。位置 p_1 = 0, p_{t+1} = p_t + G_t。a_i = p_i, b_i = p_{2j+1−i}（i = 1..j）。
縮約座標は最初の 2j−1 個の弧（最後の弧 = 1 − Σ）。

  ψ_i: j-列 → 3-列 (ℓ_1, ℓ_2, ℓ_i): 弧 (a2−a1, a_i−a2, b_i−a_i, b2−b_i, b1−b2)
  δ:   j-列 → (j−1)-列（いちばん内側の ℓ_j を消す）
  π:   j-列 → 外側の対 (ℓ_1, ℓ_2) の 2-列の縮約座標 (a2−a1, b2−a2, b1−b2)

j ≥ 4 で: j-列が許される ⇔ δ(列) が許される ∧ ψ_j(列) が許される
（ℓ_1, ℓ_2 が点 P を決め、ℓ_3..ℓ_{j−1} と ℓ_j がどれも P を通る）。
どの写像も位置の差なので線形（定数項なし）。平行（P が無限遠）⇔ ℓ_1 ∥ ℓ_2 ⇔ G_1 = G_{2j−1}。
"""
from __future__ import annotations

from fractions import Fraction as Fr

from cla.ehrhart import rref, param, nonempty_open, flat_from_point_dirs


def positions(j):
    """位置 p_1..p_{2j} を縮約座標 G_1..G_{2j−1} の線形結合（係数ベクトル）で。"""
    d = 2 * j - 1
    pos = [[0] * d]
    for t in range(d):
        v = list(pos[-1])
        v[t] += 1
        pos.append(v)
    return pos  # pos[t] は p_{t+1}


def _a(j, i):
    return positions(j)[i - 1]


def _b(j, i):
    return positions(j)[2 * j - i]


def _diff(u, v):
    return [x - y for x, y in zip(u, v)]


def psi(j, i):
    """ψ_i の行列（5 × (2j−1)）。"""
    a1, a2, ai = _a(j, 1), _a(j, 2), _a(j, i)
    b1, b2, bi = _b(j, 1), _b(j, 2), _b(j, i)
    return [_diff(a2, a1), _diff(ai, a2), _diff(bi, ai), _diff(b2, bi), _diff(b1, b2)]


def delta(j):
    """δ の行列（(2j−3) × (2j−1)）: ℓ_j を消した (j−1)-列の最初の 2j−3 個の弧。"""
    pts = [_a(j, i) for i in range(1, j)] + [_b(j, i) for i in range(j - 1, 0, -1)]
    return [_diff(pts[t + 1], pts[t]) for t in range(len(pts) - 1)]


def pair_map(j):
    a1, a2 = _a(j, 1), _a(j, 2)
    b1, b2 = _b(j, 1), _b(j, 2)
    return [_diff(a2, a1), _diff(b2, a2), _diff(b1, b2)]


def pullback(E, M, d_src):
    """target の平坦 {a·y = b}（E）を y = M x で引き戻した方程式（x ∈ R^{d_src}）。"""
    rows = []
    for row in E:
        a, b = row[:-1], row[-1]
        rows.append([sum(Fr(a[t]) * M[t][c] for t in range(len(M))) for c in range(d_src)] + [Fr(b)])
    return rows


def image_flat(E, d, M):
    """平坦 E ⊂ R^d の線形写像 M による像（方程式）。"""
    P, D, piv, free = param(E, d)
    mP = [sum(Fr(M[t][c]) * P[c] for c in range(d)) for t in range(len(M))]
    mD = [[sum(Fr(M[t][c]) * v[c] for c in range(d)) for t in range(len(M))] for v in D]
    # mD の独立な行だけ
    R = rref([row + [Fr(0)] for row in mD], len(M)) if mD else ()
    dirs = [list(row[:-1]) for row in R] if R else []
    return flat_from_point_dirs(mP, dirs, len(M))


def point_eqs(p):
    d = len(p)
    return tuple(tuple([Fr(1) if c == r else Fr(0) for c in range(d)] + [Fr(p[r])]) for r in range(d))


def parallel_eq(j):
    """H_j = {G_1 = G_{2j−1}}（ℓ_1 ∥ ℓ_2）。"""
    d = 2 * j - 1
    row = [Fr(0)] * (d + 1)
    row[0] = Fr(1)
    row[d - 1] = Fr(-1)
    return (tuple(row),)


def in_parallel(E, j):
    """片 E が H_j に含まれる（全体が平行 = 無限遠）。"""
    d = 2 * j - 1
    R = rref(list(E) + list(parallel_eq(j)), d)
    return R == E


def next_pieces(prev, j, pieces3, verbose=False):
    """prev: (j−1)-片（方程式, R^{2j−3}）のリスト、pieces3: 3-片（方程式, R^5）のリスト。j-片（R^{2j−1}）を返す。"""
    d = 2 * j - 1
    # 有限の外部の点の部分配置は平行でないので、平行の片（H に含まれるもの）は使わない
    prev = [E for E in prev if not in_parallel(E, j - 1)]
    pieces3 = [E for E in pieces3 if not in_parallel(E, 3)]
    Dm = delta(j)
    Pm = psi(j, j)
    # 外側の対の像で候補を絞る
    pm_prev = pair_map(j - 1)
    pm3 = pair_map(3)
    img_prev = [image_flat(E, 2 * j - 3, pm_prev) for E in prev]
    img3 = [image_flat(E, 5, pm3) for E in pieces3]
    # 点の像はハッシュ
    from collections import defaultdict
    pt3 = defaultdict(list)
    pos3 = []
    for k, I in enumerate(img3):
        if len(I) == 3:
            pt3[tuple(r[-1] for r in I)].append(k)
        else:
            pos3.append(k)
    out = set()
    for i, (E, I) in enumerate(zip(prev, img_prev)):
        if len(I) == 3:
            h = tuple(r[-1] for r in I)
            cands = list(pt3.get(h, []))
            for k in pos3:
                if all(sum(r[c] * h[c] for c in range(3)) == r[-1] for r in img3[k]):
                    cands.append(k)
        else:
            cands = []
            for k, I3 in enumerate(img3):
                if rref(list(I) + list(I3), 3) is not None:
                    cands.append(k)
        for k in cands:
            rows = pullback(E, Dm, d) + pullback(pieces3[k], Pm, d)
            R = rref(rows, d)
            if R is None or R in out:
                continue
            if nonempty_open(R, d) and not in_parallel(R, j):
                out.add(R)
        if verbose and i % 200 == 0:
            print(f"  j={j}: {i}/{len(prev)} prev pieces, {len(out)} new", flush=True)
    return list(out)
