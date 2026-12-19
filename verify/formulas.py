"""The closed formulas of Paper I (even n >= 4), in exact rational arithmetic: Theorem 1.1 and Theorem 7.3."""
from __future__ import annotations

from fractions import Fraction as F


def d(n: int, m: int) -> int:
    return 1 if n % m == 0 else 0


def _tail(n: int, terms) -> F:
    return sum((F(c) * n * d(n, m) for m, c in terms), F(0))


def V(n: int) -> F:
    return (F(3 * n**4 - 35 * n**3 + 186 * n**2 - 232 * n + 24, 24) - 5 * n * d(n, 4)
            - F(4 * n * (15 * n - 86), 3) * d(n, 6)
            + _tail(n, [(12, 116), (18, 168), (24, 103), (30, -78), (42, -186), (60, -876), (84, -384),
                        (90, -240), (120, -384), (210, -240)]))


def X(n: int) -> F:
    return n * (F(n**3, 12) - n**2 + F(65 * n, 12) - F(15, 2) - F(7, 2) * d(n, 4)
                + (71 - F(25 * n, 2)) * d(n, 6)
                + sum(c * d(n, m) for m, c in [(12, 74), (18, 108), (24, 68), (30, -40), (42, -104),
                                               (60, -546), (84, -240), (90, -144), (120, -240), (210, -144)]))


def x(n: int, k: int) -> F:
    """Points outside the circle on exactly k >= 2 lines."""
    if k == 2:
        v = (F(n**3, 12) - F(19 * n**2, 16) + F(89 * n, 12) - F(43, 4)
             - F(21, 4) * d(n, 4) + (93 - F(33 * n, 2)) * d(n, 6)
             + sum(c * d(n, m) for m, c in [(12, 99), (18, 150), (24, 98), (30, -14),
                                            (42, -116), (60, -732), (84, -348),
                                            (90, -216), (120, -348), (210, -216)]))
        return n * v
    if k == 3:
        v = (F(3, 16) * n**2 - 2 * n + F(13, 4) + F(7, 4) * d(n, 4) + (F(17 * n, 6) - 15) * d(n, 6)
             + sum(c * d(n, m) for m, c in [(12, -19), (18, -34), (24, -30), (30, -37), (42, -4), (60, 136),
                                            (84, 108), (90, 72), (120, 108), (210, 72)]))
    elif k == 4:
        v = ((F(11 * n, 12) - F(11, 2)) * d(n, 6)
             + sum(c * d(n, m) for m, c in [(12, F(-9, 2)), (18, -8), (24, 2), (30, 4), (42, 8), (60, 50),
                                            (84, -6), (120, -6)]))
    elif k == 5:
        v = ((F(n, 4) - F(3, 2)) * d(n, 6)
             + sum(c * d(n, m) for m, c in [(12, F(-3, 2)), (24, -2), (30, 2), (42, 8), (84, 6), (120, 6)]))
    elif k == 6:
        v = F(4 * d(n, 30) - 4 * d(n, 60))
    elif k == 7:
        v = F(d(n, 30) + 4 * d(n, 60))
    else:
        v = F(0)
    return n * v


def E(n: int) -> F:
    return (F(n * (2 * n**3 - 21 * n**2 + 104 * n - 132), 8) - F(15 * n, 2) * d(n, 4)
            - F(n * (63 * n - 362), 2) * d(n, 6)
            + _tail(n, [(12, 182), (18, 258), (24, 158), (30, -156), (42, -304), (60, -1372), (84, -588),
                        (90, -360), (120, -588), (210, -360)]))


def Fr(n: int) -> F:
    """Bounded regions."""
    return (F(n * (n - 2) * (3 * n**2 - 22 * n + 82), 24) - F(5 * n, 2) * d(n, 4)
            - F(n * (69 * n - 398), 6) * d(n, 6)
            + _tail(n, [(12, 66), (18, 90), (24, 55), (30, -78), (42, -118), (60, -496), (84, -204),
                        (90, -120), (120, -204), (210, -120)]))


def L(n: int, k: int) -> F:
    """The number of admissible k-lists (Theorem 7.3 of Paper I), for even n >= 4 and k >= 3."""
    if k == 3:
        return (F(3 * n * n, 8) - 4 * n + F(13, 2) + F(7, 2) * d(n, 4) + (18 * n - 104) * d(n, 6)
                + sum(c * d(n, m) for m, c in [(12, -104), (18, -132), (24, -84), (30, 228), (42, 216), (60, 792),
                                               (84, 288), (90, 144), (120, 288), (210, 144)]))
    if k == 4:
        return ((F(13 * n, 3) - 26) * d(n, 6)
                + sum(c * d(n, m) for m, c in [(12, -24), (18, -16), (24, -16), (30, 218), (42, 96), (60, 260),
                                               (84, 48), (120, 48)]))
    if k == 5:
        return ((F(n, 2) - 3) * d(n, 6)
                + sum(c * d(n, m) for m, c in [(12, -3), (24, -4), (30, 94), (42, 16), (60, 120), (84, 12),
                                               (120, 12)]))
    if k == 6:
        return F(22 * d(n, 30) + 48 * d(n, 60))
    if k == 7:
        return F(2 * d(n, 30) + 8 * d(n, 60))
    return F(0)
