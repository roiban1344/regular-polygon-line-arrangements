"""Exhaustive finite classification and count proof for Paper II.

The monodromy argument restricts non-kite totally crossing configurations
to primitive denominators dividing 24 or 60. Every line through a
normalized non-kite point has its endpoints in mu_240. The reduction to
gcd(n, 240) in Paper II then makes the following computation exhaustive
for all n. Only Python's standard library and integer arithmetic are used.
"""
from __future__ import annotations

import argparse
import csv
from collections import Counter
from itertools import combinations
from math import gcd
from pathlib import Path

from arrangement import concurrent, crosses

ROOT = Path(__file__).resolve().parents[1]
MODULUS = 240


def canonical_arcs(arcs):
    return min(
        a[i:] + a[:i]
        for a in (arcs, arcs[::-1])
        for i in range(4)
    )


def is_kite(arcs):
    a, b, c, d = arcs
    return (a == b and c == d) or (a == d and b == c)


def is_centre(arcs):
    a, b, c, d = arcs
    return a == c and b == d


def arc_lines(arcs, scale=1):
    """Two diagonals of the inscribed quadrilateral starting at vertex 0."""
    a, b, c, _ = arcs
    return ((0, scale * (a + b)), (scale * a, scale * (a + b + c)))


def act(lines, u, n, shift=0):
    return tuple(sorted(tuple(sorted(((u * i + shift) % n, (u * j + shift) % n)))
                        for i, j in lines))


def rotation_class(lines, n):
    """Canonical full line set modulo rotations; a representative contains 0."""
    return min(act(lines, 1, n, -v) for v in {i for line in lines for i in line})


def fully_crossing(arcs, d):
    lines = arc_lines(arcs)
    return all(crosses(*act(lines, u, d))
               for u in range(1, d) if gcd(u, d) == 1)


def conjugate_arcs(arcs, u, d):
    a, b, c, _ = arcs
    p = sorted(v * u % d for v in (0, a, a + b, a + b + c))
    return canonical_arcs((p[1] - p[0], p[2] - p[1], p[3] - p[2], d + p[0] - p[3]))


def orbit_size(arcs, d):
    images = {u: conjugate_arcs(arcs, u, d)
              for u in range(1, d) if gcd(u, d) == 1}
    size = len(set(images.values()))
    assert size in (1, 2)
    if size == 2:
        assert d % 5 == 0 and all((image == arcs) == (u % 5 in (1, 4))
                                 for u, image in images.items())
    return size


def sporadic_types():
    result = []
    for d in range(4, 61):
        if 24 % d and 60 % d:
            continue
        for a, b, c in combinations(range(1, d), 3):
            arcs = (a, b - a, c - b, d - c)
            if (gcd(*arcs) != 1 or canonical_arcs(arcs) != arcs
                    or is_centre(arcs) or is_kite(arcs)):
                continue
            if fully_crossing(arcs, d):
                result.append((d, arcs))
    return result


def all_lines(pair, n):
    l1, l2 = pair
    assert len(set(l1 + l2)) == 4 and (sum(l1) - sum(l2)) % n != 0
    return tuple(line for line in combinations(range(n), 2)
                 if concurrent(l1, l2, line, n))


def has_kite(lines, n):
    for a, b in lines:
        if 2 * (b - a) == n:
            if any(line != (a, b) and (sum(line) - 2 * a) % n == 0
                   for line in lines):
                return True
    return False


def normalized_seeds(types):
    """All orientation choices of sporadic types, with full incidence at 240."""
    seeds = []
    for d, arcs in types:
        pair = arc_lines(arcs, MODULUS // d)
        for sign in (1, -1):
            reflected = act(pair, sign, MODULUS)
            full = all_lines(reflected, MODULUS)
            assert len(full) >= 2
            seeds.append((d, full))
    return seeds


def orbits_for_divisor(seeds, d):
    step = MODULUS // d
    orbits = set()
    for denom, full in seeds:
        if d % denom:
            continue
        restricted = tuple((i // step, j // step) for i, j in full
                           if i % step == j % step == 0)
        assert len(restricted) >= 2
        orbits.add(rotation_class(restricted, d))
    return sorted(orbits)


def projective_orders(d, arcs):
    (a, c), (b, e) = arc_lines(arcs)
    return (d // gcd(d, c - a), d // gcd(d, e - b),
            d // gcd(d, b + e - a - c))


def monodromy_group(orders):
    # Section 3: only the three polyhedral groups are possible.
    if 5 in orders:
        return "A5"
    if 4 in orders:
        return "S4"
    assert sorted(orders) in ([2, 3, 3], [3, 3, 3])
    return "A4"


def expected(d):
    """The coefficient of n beyond the kite count, and coefficients of T_k."""
    delta = lambda m: int(d % m == 0)
    if d % 2:
        return 6 * delta(15), 0, 0, 0
    return (delta(6) + 2 * delta(10) + 2 * delta(12) + 2 * delta(20)
            + delta(24) + 4 * delta(30) + 4 * delta(60),
            2 * (delta(12) + delta(20) + delta(30)),
            delta(24) + 2 * delta(30) - 2 * delta(60),
            2 * delta(60))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--output", type=Path,
                        default=ROOT / "data" / "totally-interior-orbits.csv")
    parser.add_argument("--types-output", type=Path,
                        default=ROOT / "data" / "monodromy-types.csv")
    args = parser.parse_args()
    types = sporadic_types()
    with (ROOT / "data" / "galois-types.csv").open(encoding="utf-8") as stream:
        previous = {(int(r["d"]), tuple(int(r[f"g{i}"]) for i in range(1, 5)))
                    for r in csv.DictReader(stream) if r["kind"] == "sporadic"}
    assert set(types) == previous and len(types) == 30
    print("30 non-kite types, exhaustive by the denominator bound", flush=True)
    groups = Counter()
    orbit_sizes = Counter()
    with args.types_output.open("w", encoding="utf-8", newline="") as stream:
        writer = csv.writer(stream, lineterminator="\n")
        writer.writerow(("d", "g1", "g2", "g3", "g4", "order_A", "order_B",
                         "order_C", "orbit_size", "projective_group"))
        for d, arcs in types:
            orders = projective_orders(d, arcs)
            group = monodromy_group(orders)
            groups[group] += 1
            size = orbit_size(arcs, d)
            orbit_sizes[size] += 1
            writer.writerow((d, *arcs, *orders, size, group))
    assert groups == Counter({"A4": 3, "S4": 5, "A5": 22})
    assert orbit_sizes == Counter({1: 10, 2: 20})
    print("Projective groups:", dict(sorted(groups.items())), flush=True)

    seeds = normalized_seeds(types)
    rows = []
    print("gcd(n,240) | extra points/n | T3/n | T4/n | T5/n")
    for d in range(1, MODULUS + 1):
        if MODULUS % d:
            continue
        orbits = orbits_for_divisor(seeds, d)
        counts = Counter(map(len, orbits))
        extras = 0
        for index, lines in enumerate(orbits, 1):
            kite = has_kite(lines, d)
            extras += not kite
            rows.append((d, index, len(lines), int(kite),
                         " ".join(f"{i}-{j}" for i, j in lines)))
        assert all(k <= 5 for k in counts)
        actual = (extras, counts[3], counts[4], counts[5])
        assert actual == expected(d), (d, actual, expected(d))
        print(f"{d:10d} | {extras:14d} | {counts[3]:4d} | {counts[4]:4d} | {counts[5]:4d}", flush=True)

    with args.output.open("w", encoding="utf-8", newline="") as stream:
        writer = csv.writer(stream, lineterminator="\n")
        writer.writerow(("gcd_n_240", "orbit", "multiplicity", "has_kite", "incident_lines"))
        writer.writerows(rows)


if __name__ == "__main__":
    main()
