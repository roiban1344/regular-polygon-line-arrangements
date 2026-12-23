#!/usr/bin/env python3
"""Independent lightweight checks for the arithmetic manuscript tables.

Only Python's standard library is required. The full exact enumeration and
character-sum reproduction is performed by reproduce_arithmetic.sh.
"""
from collections import Counter
import csv
from fractions import Fraction
from itertools import product
from math import gcd
from pathlib import Path

DATA = Path(__file__).resolve().parents[1] / "data"


def read(name):
    with (DATA / name).open(newline="") as source:
        return list(csv.DictReader(source))


def radius_tables():
    """Compare the radius catalogue with Paper XII."""
    expected = {
        "1/4": ({6: 1}, 2, 1),
        "1/3": ({6: 1}, 3, 3),
        "1/2": ({8: 1, 12: 1, 24: -1}, 2, 2),
        "2/3": ({12: 1, 15: 2}, 3, 6),
        "3/4": ({12: 1, 20: 2, 24: 2}, 2, 3),
        "5/4": ({20: 2, 24: 2}, 2, 5),
        "4/3": ({30: 2}, 3, 12),
        "3/2": ({12: 1}, 2, 6),
        "5/3": ({12: 2}, 3, 15),
        "2": ({12: 1, 14: 2, 15: 4, 30: -2}, 1, 2),
        "5/2": ({12: 2}, 2, 10),
        "3": ({6: 1, 8: 2}, 1, 3),
        "7": ({6: 2}, 1, 7),
    }
    expected = {Fraction(radius): values for radius, values in expected.items()}
    pairs = read("rational-radius-primitive-pairs.csv")
    assert len(pairs) == 79
    assert {int(row["denominator"]) for row in pairs} == {6, 8, 12, 14, 15, 20, 24, 30, 42}
    assert {Fraction(int(row["radius_numerator"]), int(row["radius_denominator"]))
            for row in pairs} == expected.keys()
    coefficients = read("rational-radius-coefficients.csv")
    assert len(coefficients) == 40
    totals = {radius: Counter() for radius in expected}
    for row in coefficients:
        radius = Fraction(int(row["radius_numerator"]), int(row["radius_denominator"]))
        totals[radius][int(row["divisor"])] += int(row["coefficient_n_delta_d"])
    for radius, (counts, _, _) in expected.items():
        assert {d: v for d, v in totals[radius].items() if v} == counts
    coordinates = read("rational-radius-coordinate-classes.csv")
    assert len(coordinates) == 32
    for row in coordinates:
        radius = Fraction(row["radius_squared"])
        _, multiplier, norm = expected[radius]
        assert int(row["integral_multiplier"]) == multiplier
        assert int(row["integer_norm"]) == norm == multiplier * multiplier * radius
    types = read("weil-coordinate-geometric-types.csv")
    assert len(types) == 9
    print("XII.3–4: 13 radius formulas, 79 primitive pairs, 40 coefficients, 32 coordinate classes, 9 types.")


def subgroup(p, n):
    values = []
    value = 1
    while value not in values:
        values.append(value)
        value = value * p % n
    return frozenset(values)


def direct_pure_count(n, group):
    """Enumerate actual ordered four-tuples, independently of energy counting."""
    units = {u for u in range(1, n) if gcd(u, n) == 1}
    cosets = []
    while units:
        representative = min(units)
        coset = {representative * v % n for v in group}
        cosets.append(coset)
        units.difference_update(coset)
    f = len(group)
    sums = [tuple(sum((u * b) % n for u in coset) for coset in cosets) for b in range(n)]
    count = 1
    for a, b, c in product(range(1, n), repeat=3):
        d = (-a - b - c) % n
        if d and all(sum(values) == 2 * n * f for values in zip(sums[a], sums[b], sums[c], sums[d])):
            count += 1
    return count


def preservation():
    rows = read("fermat-composite-picard.csv")
    assert len(rows) == 1614
    checked = 0
    unchanged = 0
    for row in rows:
        n = int(row["degree"])
        p = int(row["p_residues"].split(";")[0])
        geometric = int(row["picard_reduction"])
        classical = int(row["picard_complex"])
        group = subgroup(p, n)
        assert len(group) == int(row["frobenius_order"])
        criterion = p % n == 1 or ((p * p + p + 1) % n == 0 and gcd(p - 1, n) == 1)
        assert (geometric == classical) == criterion
        if criterion and len(group) > 1:
            unchanged += 1
        if n <= 30:
            assert direct_pure_count(n, group) == geometric
            checked += 1
    assert unchanged == 20
    print(f"XIII.5: preservation agrees in all 1614 cases; independently enumerated {checked} smaller cases.")


def main():
    radius_tables()
    preservation()


if __name__ == "__main__":
    main()
