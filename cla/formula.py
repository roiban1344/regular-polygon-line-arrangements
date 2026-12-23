"""交点数・重複度の公式（論文 I、XV）。

  I(n): 内部の交点（中心を含む）= Poonen–Rubinstein Theorem 1 [既知]
  X(n): 外部の交点
  V(n) = n + I(n) + X(n)                      (OEIS A146212)
  edges(n) = Σ_P k_P − C(n,2)                 (OEIS A344899: 有界な辺)
  polygons(n) = edges(n) − V(n) + 1           (OEIS A344857: 有界な領域, Euler)

外部の k 重点の個数 x_k(n)（偶数 n）は n × (tame 関数)。
"""
from __future__ import annotations

from fractions import Fraction as F
from math import comb


def d(n: int, m: int) -> int:
    return 1 if n % m == 0 else 0


def I_PR(n: int) -> int:
    """Poonen–Rubinstein: 内部の交点数（中心を含む）。"""
    if n < 4:
        return 0
    v = F(comb(n, 4))
    v += F(-5 * n**3 + 45 * n**2 - 70 * n + 24, 24) * d(n, 2)
    v -= F(3 * n, 2) * d(n, 4)
    v += F(-45 * n**2 + 262 * n, 6) * d(n, 6)
    for c, m in ((42, 12), (60, 18), (35, 24), (-38, 30), (-82, 42), (-330, 60),
                 (-144, 84), (-96, 90), (-144, 120), (-96, 210)):
        v += c * n * d(n, m)
    return int(v)


# 外部の k 重点数 / n の係数（偶数 n）。キー: 基底関数名
X_COEF = {
    2: {"n^3": F(1, 12), "n^2": F(-19, 16), "n": F(89, 12), "1": F(-43, 4), "d4": F(-21, 4), "n d6": F(-33, 2),
        "d6": 93, "d12": 99, "d24": 98, "d18": 150, "d30": -14, "d42": -116, "d60": -732, "d84": -348,
        "d90": -216, "d120": -348, "d210": -216},
    3: {"n^2": F(3, 16), "n": -2, "1": F(13, 4), "d4": F(7, 4), "n d6": F(17, 6), "d6": -15, "d12": -19,
        "d24": -30, "d18": -34, "d30": -37, "d42": -4, "d60": 136, "d84": 108, "d90": 72, "d120": 108, "d210": 72},
    4: {"n d6": F(11, 12), "d6": F(-11, 2), "d12": F(-9, 2), "d24": 2, "d18": -8, "d30": 4, "d42": 8, "d60": 50,
        "d84": -6, "d120": -6},
    5: {"n d6": F(1, 4), "d6": F(-3, 2), "d12": F(-3, 2), "d24": -2, "d30": 2, "d42": 8, "d84": 6, "d120": 6},
    6: {"d30": 4, "d60": -4},
    7: {"d30": 1, "d60": 4},
}


def _basis(n: int, name: str):
    if name == "n^3":
        return n**3
    if name == "n^2":
        return n**2
    if name == "n":
        return n
    if name == "1":
        return 1
    if name.startswith("n d"):
        return n * d(n, int(name[3:]))
    if name.startswith("d"):
        return d(n, int(name[1:]))
    raise KeyError(name)


def x_k(n: int, k: int) -> int:
    """外部の k 重点の個数。奇数 n は Rigby により単純交点のみ。"""
    if n % 2:
        return n * (n - 1) * (n - 3) * (2 * n - 7) // 24 if k == 2 else 0
    v = n * sum(F(c) * _basis(n, b) for b, c in X_COEF.get(k, {}).items())
    assert v.denominator == 1
    return int(v)


def X(n: int) -> int:
    return sum(x_k(n, k) for k in range(2, 8))


def V(n: int) -> int:
    return n + I_PR(n) + X(n)


def X_closed(n: int) -> int:
    """外部の交点数の閉じた式（偶数 n）。"""
    if n % 2:
        return n * (n - 1) * (n - 3) * (2 * n - 7) // 24
    v = F(n**3, 12) - n**2 + F(65 * n, 12) - F(15, 2) - F(7, 2) * d(n, 4) - F(25, 2) * n * d(n, 6) + 71 * d(n, 6) \
        + 74 * d(n, 12) + 68 * d(n, 24) + 108 * d(n, 18) - 40 * d(n, 30) - 104 * d(n, 42) - 546 * d(n, 60) \
        - 240 * d(n, 84) - 144 * d(n, 90) - 240 * d(n, 120) - 144 * d(n, 210)
    v *= n
    assert v.denominator == 1
    return int(v)


def R_PR(n: int) -> int:
    """Poonen–Rubinstein Theorem 2: 対角線で分けられた内部の領域数。"""
    if n < 3:
        return 0
    v = F(n**4 - 6 * n**3 + 23 * n**2 - 42 * n + 24, 24)
    v += F(-5 * n**3 + 42 * n**2 - 40 * n - 48, 48) * d(n, 2)
    v -= F(3 * n, 4) * d(n, 4)
    v += F(-53 * n**2 + 310 * n, 12) * d(n, 6)
    for c, m in ((F(49, 2), 12), (32, 18), (19, 24), (-36, 30), (-50, 42), (-190, 60),
                 (-78, 84), (-48, 90), (-78, 120), (-48, 210)):
        v += c * n * d(n, m)
    return int(v)


def sum_k_interior(n: int) -> int:
    """内部の点（中心を含む）の重複度の和 Σ k_P。内部の Euler の公式から: R = (n + n(n−3)/2 + Σk) − (n + I) + 1。"""
    return R_PR(n) + I_PR(n) - n * (n - 3) // 2 - 1


def sum_k_exterior(n: int) -> int:
    return sum(k * x_k(n, k) for k in range(2, 8))


def edges(n: int) -> int:
    """有界な辺の本数（OEIS A344899）: 各直線上の p 点は p−1 本の有界な辺を作る。"""
    total_k = n * (n - 1) + sum_k_interior(n) + sum_k_exterior(n)
    return total_k - comb(n, 2)


def polygons(n: int) -> int:
    """有界な領域の個数（OEIS A344857）。"""
    return edges(n) - V(n) + 1


def _dsum(n, terms):
    return sum(F(c) * n * d(n, m) for m, c in terms)


def V_closed(n: int) -> int:
    """交点の総数 A146212（偶数 n ≥ 4）。"""
    assert n % 2 == 0
    v = F(3 * n**4 - 35 * n**3 + 186 * n**2 - 232 * n + 24, 24) - 5 * n * d(n, 4) - F(4 * n * (15 * n - 86), 3) * d(n, 6)
    v += _dsum(n, [(12, 116), (18, 168), (24, 103), (30, -78), (42, -186), (60, -876), (84, -384), (90, -240),
                   (120, -384), (210, -240)])
    return int(v)


def edges_closed(n: int) -> int:
    """有界な辺 A344899（偶数 n ≥ 4）。"""
    assert n % 2 == 0
    v = F(n * (2 * n**3 - 21 * n**2 + 104 * n - 132), 8) - F(15 * n, 2) * d(n, 4) - F(n * (63 * n - 362), 2) * d(n, 6)
    v += _dsum(n, [(12, 182), (18, 258), (24, 158), (30, -156), (42, -304), (60, -1372), (84, -588), (90, -360),
                   (120, -588), (210, -360)])
    return int(v)


def polygons_closed(n: int) -> int:
    """有界な領域 A344857（偶数 n ≥ 4）。"""
    assert n % 2 == 0
    v = F(n * (n - 2) * (3 * n**2 - 22 * n + 82), 24) - F(5 * n, 2) * d(n, 4) - F(n * (69 * n - 398), 6) * d(n, 6)
    v += _dsum(n, [(12, 66), (18, 90), (24, 55), (30, -78), (42, -118), (60, -496), (84, -204), (90, -120),
                   (120, -204), (210, -120)])
    return int(v)
