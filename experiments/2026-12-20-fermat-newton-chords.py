"""Exact Fermat-surface Newton and pure-eigenvalue counts via four-arc indices.

For every 3 <= n <= 30 and cyclic subgroup H of the unit group, count
primitive-cohomology indices by Newton slope at H and purity on every coset.
Independently check the n/8 conversion to chord-pair counts for n = 6, 9, 12.
No finite-field arithmetic or floating-point operations are used.
"""

import csv
from collections import Counter
from itertools import combinations, combinations_with_replacement
from math import factorial, gcd, prod
from pathlib import Path


def subgroups(n):
    units = [u for u in range(1, n) if gcd(u, n) == 1]
    groups = {}
    for u in units:
        group = {1}
        x = u
        while x != 1:
            group.add(x)
            x = x * u % n
        groups.setdefault(tuple(sorted(group)), []).append(u)
    for group, generators in sorted(groups.items()):
        remaining = set(units)
        cosets = []
        while remaining:
            u = min(remaining)
            coset = tuple(sorted(u * v % n for v in group))
            cosets.append(coset)
            remaining.difference_update(coset)
        yield group, generators, cosets


def winding(b, u, n):
    return sum(u * x % n for x in b) // n - 2


def index_types(n):
    for a, b, c in combinations_with_replacement(range(1, n), 3):
        d = (-a - b - c) % n
        if d < c:
            continue
        index = a, b, c, d
        multiplicity = factorial(4) // prod(factorial(k) for k in Counter(index).values())
        decomposable = any((x + y) % n == 0 for x, y in combinations(index, 2))
        yield index, multiplicity, decomposable


def count_chords(n, group, cosets):
    """Direct unordered pairs of finite chords with four distinct endpoints."""
    middle, pure = 0, 0
    for a, b, c, d in combinations(range(n), 4):
        for (i, j), (k, l) in (((a, b), (c, d)), ((a, c), (b, d)), ((a, d), (b, c))):
            if (i + j - k - l) % n == 0:
                continue
            index = ((k - i) % n, (j - k) % n, (l - j) % n, (i - l) % n)
            if sum(winding(index, u, n) for u in group) == 0:
                middle += 1
                if all(sum(winding(index, u, n) for u in coset) == 0 for coset in cosets):
                    pure += 1
    return middle, pure


def rows():
    for n in range(3, 31):
        types = list(index_types(n))
        decomposable = sum(multiplicity for _, multiplicity, dec in types if dec)
        assert decomposable == 3 * (n - 1) * (n - 2) + (n % 2 == 0)
        b2 = 1 + sum(multiplicity for _, multiplicity, _ in types)
        assert b2 == n**3 - 4*n**2 + 6*n - 2
        units = [u for u in range(1, n) if gcd(u, n) == 1]
        signatures = [(dict((u, winding(index, u, n)) for u in units), multiplicity)
                      for index, multiplicity, dec in types if not dec]
        for group, generators, cosets in subgroups(n):
            slope = Counter({0: 1 + decomposable})
            pure = 1 + decomposable
            for signature, multiplicity in signatures:
                value = sum(signature[u] for u in group)
                slope[value] += multiplicity
                if value == 0 and all(sum(signature[u] for u in coset) == 0 for coset in cosets):
                    pure += multiplicity
            assert sum(slope.values()) == b2
            assert all(slope[v] == slope[-v] for v in slope)
            middle_pairs, rem = divmod(n * (slope[0] - 1 - decomposable), 8)
            assert rem == 0
            pure_pairs, rem = divmod(n * (pure - 1 - decomposable), 8)
            assert rem == 0
            if n in (6, 9, 12):
                assert count_chords(n, group, cosets) == (middle_pairs, pure_pairs)
            if n - 1 in group:
                assert pure == b2 and slope[0] == b2
            yield (n, ";".join(map(str, generators)), len(group), b2, slope[0], pure,
                   middle_pairs, pure_pairs, ";".join(f"{len(group)+v}/{len(group)}:{c}" for v, c in sorted(slope.items())))


if __name__ == "__main__":
    output = Path(__file__).resolve().parents[1] / "data/fermat-newton-chord-counts.csv"
    data = list(rows())
    with output.open("w", newline="") as file:
        writer = csv.writer(file)
        writer.writerow(("degree", "p_residues", "frobenius_order", "b2", "slope_one", "pure",
                         "middle_chord_pairs", "pure_chord_pairs", "slopes_with_multiplicity"))
        writer.writerows(data)
    print(len(data), "degree/subgroup cases")
    for row in data:
        if row[0] == 9:
            print(row)
