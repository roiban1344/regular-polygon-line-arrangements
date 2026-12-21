"""Paper I and Poonen–Rubinstein counts for all n, used by Papers X and XI."""
from fractions import Fraction as F
from math import comb
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
import formulas


def d(n, m):
    return int(n % m == 0)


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


def x_k(n, k):
    if n % 2:
        return n * (n - 1) * (n - 3) * (2*n - 7) // 24 if k == 2 else 0
    result = formulas.x(n,k)
    assert result == int(result)
    return int(result)


def X(n):
    return sum(x_k(n,k) for k in range(2,8))


def X_closed(n):
    if n % 2:
        return n * (n - 1) * (n - 3) * (2*n - 7) // 24
    result = formulas.X(n)
    assert result == int(result)
    return int(result)
