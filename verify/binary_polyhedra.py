"""Independent construction of the exceptional universal chord sets.

Each quaternion coordinate is (a+b sqrt(D))/4. The binary tetrahedral,
octahedral and icosahedral groups are enumerated using their exact
quaternion coordinates. A stabilizer of a ray and a coset carrying it
to a second ray determine roots-of-unity chord endpoints via eigenvalues.
No floating point is used.
"""
from __future__ import annotations

import argparse
import csv
from collections import Counter
from fractions import Fraction as F
from itertools import combinations, permutations, product
from math import gcd
from pathlib import Path

from arrangement import concurrent, crosses
from totally_interior import act, expected, has_kite, is_kite, rotation_class
from moment_examples import Field

ROOT = Path(__file__).resolve().parents[1]
N = 120
ZERO = (0, 0)
ONE = ((4, 0), ZERO, ZERO, ZERO)

# Multiplication of quaternion basis elements: (index, sign).
BASIS = (
    ((0, 1), (1, 1), (2, 1), (3, 1)),
    ((1, 1), (0, -1), (3, 1), (2, -1)),
    ((2, 1), (3, -1), (0, -1), (1, 1)),
    ((3, 1), (2, 1), (1, -1), (0, -1)),
)


def quadratic_mul(x, y, D):
    a, b = x
    c, e = y
    return a * c + D * b * e, a * e + b * c


def neg(x):
    return -x[0], -x[1]


def quaternion_conjugate(q):
    return (q[0], *(neg(v) for v in q[1:]))


def quaternion_mul(q, r, D):
    out = [[0, 0] for _ in range(4)]
    for i, x in enumerate(q):
        for j, y in enumerate(r):
            k, sign = BASIS[i][j]
            a, b = quadratic_mul(x, y, D)
            out[k][0] += sign * a
            out[k][1] += sign * b
    assert all(a % 4 == b % 4 == 0 for a, b in out), (q, r, D)
    return tuple((a // 4, b // 4) for a, b in out)


def binary_group(kind):
    """Coordinates of the vertices of the binary polyhedral groups."""
    Q = set()
    for i in range(4):
        for sign in (-1, 1):
            q = [ZERO] * 4
            q[i] = (4 * sign, 0)
            Q.add(tuple(q))
    Q.update(tuple((2 * sign, 0) for sign in signs)
             for signs in product((-1, 1), repeat=4))
    if kind == "S4":
        for i, j in combinations(range(4), 2):
            for si, sj in product((-1, 1), repeat=2):
                q = [ZERO] * 4
                q[i], q[j] = (0, 2 * si), (0, 2 * sj)
                Q.add(tuple(q))
    elif kind == "A5":
        even = [p for p in permutations(range(4))
                if sum(p[i] > p[j] for i in range(4) for j in range(i + 1, 4)) % 2 == 0]
        for s, t, u in product((-1, 1), repeat=3):
            # 0, +/- 1/2, +/- phi/2, +/- 1/(2 phi).
            q = (ZERO, (2 * s, 0), (t, t), (-u, u))
            Q.update(tuple(q[i] for i in p) for p in even)
    return Q


def eigen_angle(real_part, D):
    """A unit quaternion has SU(2) eigenvalues exp(+/- 2 pi i angle)."""
    common = {(4, 0): F(0), (-4, 0): F(1, 2), ZERO: F(1, 4),
              (2, 0): F(1, 6), (-2, 0): F(1, 3)}
    if real_part in common:
        return common[real_part]
    if D == 2:
        return {(0, 2): F(1, 8), (0, -2): F(3, 8)}[real_part]
    return {(1, 1): F(1, 10), (-1, -1): F(2, 5),
            (-1, 1): F(1, 5), (1, -1): F(3, 10)}[real_part]


def powers(h, length, table):
    result = [ONE]
    for _ in range(1, length):
        result.append(table[result[-1], h])
    assert table[result[-1], h] == ONE
    assert len(set(result)) == length
    return result


def generated_order(h, g, table):
    seen = {ONE}
    queue = [ONE]
    for q in queue:
        for r in (h, g):
            v = table[q, r]
            if v not in seen:
                seen.add(v)
                queue.append(v)
    # The full stabilizer generator has even order, so -1 occurs.
    assert tuple(neg(x) for x in ONE) in seen
    return len(seen) // 2


def qsum(values):
    a, b = F(0), F(0)
    for x, y in values:
        a += x
        b += y
    return a, b


def quadratic_div(x, y, D):
    a, b = y
    den = F(a * a - D * b * b)
    p, q = quadratic_mul(x, (a, -b), D)
    return F(p) / den, F(q) / den


def radius_squared(h, g, D):
    """|<x,gx>|^2 = g_0^2 + (v_g dot v_h)^2 / |v_h|^2."""
    norm = qsum(quadratic_mul(x, x, D) for x in h[1:])
    dot = qsum(quadratic_mul(x, y, D) for x, y in zip(h[1:], g[1:]))
    scalar = quadratic_mul(g[0], g[0], D)
    a, b = qsum((scalar, quadratic_div(quadratic_mul(dot, dot, D), norm, D)))
    # All coordinates of h and g above were multiplied by four.
    return a / 16, b / 16


def chord_pairs(h, g, m, hpowers, table, D):
    """For h x = exp(pi i/m) x, the matrices lambda_h^-j g h^j
    send x to gx and have eigenvalues exp(2 pi i (+/- alpha_j - j/(2m))).
    """
    lines = []
    for j in range(m):
        angle = eigen_angle(table[g, hpowers[j]][0], D)
        a = N * (-F(j, 2 * m) + angle)
        b = N * (-F(j, 2 * m) - angle)
        assert a.denominator == b.denominator == 1
        i, l = sorted((int(a) % N, int(b) % N))
        assert i != l
        lines.append((i, l))
    assert len(set(lines)) == m
    vertices = {i for line in lines for i in line}
    assert len(vertices) == 2 * m
    return tuple(sorted(lines))


def kite_pair(lines):
    vertices = sorted(i for line in lines for i in line)
    arcs = tuple(vertices[(i + 1) % 4] - vertices[i] + (N if i == 3 else 0)
                 for i in range(4))
    return is_kite(arcs)


def construct(kind, D):
    Q = binary_group(kind)
    assert len(Q) == {"A4": 24, "S4": 48, "A5": 120}[kind]
    table = {(q, r): quaternion_mul(q, r, D) for q in Q for r in Q}
    assert set(table.values()) == Q
    for q in Q:
        assert table[q, quaternion_conjugate(q)] == ONE
    candidates = {}
    order_names = {12: "A4", 24: "S4", 60: "A5"}
    for h in sorted(Q):
        angle = eigen_angle(h[0], D)
        if angle not in (F(1, 4), F(1, 6), F(1, 8), F(1, 10)):
            continue
        m = int(1 / (2 * angle))
        # The full stabilizer of a ray is the centralizer of its oriented axis.
        if sum(table[h, q] == table[q, h] for q in Q) != 2 * m:
            continue
        hpowers = powers(h, 2 * m, table)
        h_inv = quaternion_conjugate(h)
        for g in sorted(Q):
            image = table[table[g, h], quaternion_conjugate(g)]
            if image in (h, h_inv):
                continue  # identical or antipodal rays
            lines = chord_pairs(h, g, m, hpowers, table, D)
            if m == 2 and kite_pair(lines):
                continue
            key = rotation_class(lines, N)
            group = order_names[generated_order(h, g, table)]
            a, b = radius_squared(h, g, D)
            radius = (a, b, D if b else 0)
            value = (group, radius)
            if key in candidates:
                assert candidates[key] == value
            candidates[key] = value
    return candidates


def contained_under_rotation(small, big):
    """Both line sets have at least two lines; small contains endpoint 0."""
    if len(small) >= len(big):
        return False
    big_set = set(big)
    return any(set(act(small, 1, N, shift)) <= big_set
               for shift in {i for line in big for i in line})


def maximal_catalogue(candidates):
    return sorted((lines, value) for lines, value in candidates.items()
                  if not any(contained_under_rotation(lines, other)
                             for other in candidates))


def count_at_divisor(catalog, d):
    # A rotation into mu_n is determined, modulo rotations of the n-gon,
    # by a coset of mu_gcd(n,120) in mu_120 containing both endpoints.
    step = N // d
    extra = 0
    counts = Counter()
    for S, _ in catalog:
        by_coset = {}
        for i, j in S:
            if i % step == j % step:
                by_coset.setdefault(i % step, []).append((i, j))
        for lines in by_coset.values():
            if len(lines) >= 2:
                counts[len(lines)] += 1
                extra += not has_kite(lines, N)
    return extra, counts[3], counts[4], counts[5]


def check_radius(field, lines, radius):
    a, b, D = radius
    p, q, r, s = (field.powers[i] for line in lines[:2] for i in line)
    numerator = field.add(p, q, field.scale(r, -1), field.scale(s, -1))
    denominator = field.add(field.mul(p, q), field.scale(field.mul(r, s), -1))
    if D == 5:
        radical = field.add(field.one, field.scale(field.add(field.root(F(1, 5)),
                                                               field.root(F(-1, 5))), 2))
    elif D == 2:
        radical = field.add(field.root(F(1, 8)), field.root(F(-1, 8)))
    else:
        radical = field.zero
    value = field.add(field.scalar(a), field.scale(radical, b))
    assert field.mul(numerator, field.conj(numerator)) == field.mul(
        value, field.mul(denominator, field.conj(denominator)))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--output", type=Path,
                        default=ROOT / "data" / "binary-polyhedral-chords.csv")
    args = parser.parse_args()
    candidates = {}
    for kind, D in (("A4", 2), ("S4", 2), ("A5", 5)):
        result = construct(kind, D)
        print(f"{kind}: {len(result)} non-kite line sets modulo rotation")
        for key, value in result.items():
            assert key not in candidates or candidates[key] == value
            candidates[key] = value
    catalog = maximal_catalogue(candidates)
    print(f"{len(candidates)} candidate line sets; {len(catalog)} maximal sets")
    rows = []
    field = Field(N)
    for index, (S, (group, (a, b, D))) in enumerate(catalog, 1):
        assert crosses(*S[:2])
        assert all(concurrent(S[0], S[1], L, N) for L in S)
        assert all(crosses(*act(S, u, N)[:2])
                   for u in range(1, N) if gcd(u, N) == 1)
        check_radius(field, S, (a, b, D))
        step = gcd(N, *(i for L in S for i in L))
        d = N // step
        lines = tuple((i // step, j // step) for i, j in S)
        rows.append((index, d, len(S), group, a, b, D,
                     " ".join(f"{i}-{j}" for i, j in lines)))
        print(index, d, len(S), group, (a, b, D), lines)

    # Independently compare with Paper II's incidence certificates at n=240.
    with (ROOT / "data" / "totally-interior-orbits.csv").open(encoding="utf-8") as stream:
        previous = {tuple(tuple(int(i) // 2 for i in line.split("-"))
                          for line in r["incident_lines"].split())
                    for r in csv.DictReader(stream) if r["gcd_n_240"] == "240"}
    assert {S for S, _ in catalog} == previous
    assert Counter(len(S) for S, _ in catalog) == Counter({2: 8, 3: 6, 4: 1, 5: 2})
    print("The 17 maximal sets agree with Paper II's independent incidence computation")
    for d in range(1, N + 1):
        if N % d == 0:
            actual = count_at_divisor(catalog, d)
            assert actual == expected(d), (d, actual, expected(d))
    print("All count formulas follow directly from the cosets modulo each divisor of 120")
    with args.output.open("w", encoding="utf-8", newline="") as stream:
        writer = csv.writer(stream, lineterminator="\n")
        writer.writerow(("id", "d", "multiplicity", "projective_group",
                         "radius_squared_rational", "radius_squared_radical_coefficient",
                         "radicand", "incident_lines"))
        writer.writerows(rows)


if __name__ == "__main__":
    main()
