#!/usr/bin/env python3
"""Check the two theoretical formulas of Paper XI against all applicable U_4 data."""
import csv
import sys
from collections import Counter, defaultdict
from math import gcd, lcm
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from all_polygon_counts import I_PR, X


def ordinary_noncentral(n, inside):
    if n < 3:
        return 0
    return I_PR(n) - int(n % 2 == 0) if inside else X(n)


def maximal_real_count(q, n, inside):
    modulus = lcm(2, q)
    e = gcd(n, modulus)
    horizontal = e // 2 - 1 - int(e % 4 == 0) if e % 2 == 0 else 0
    correction = n * ((2 if inside else 3) + horizontal) if modulus % 3 and n % 6 == 0 else 0
    return int(inside and n % 2 == 0) + (n // e) * ordinary_noncentral(e, inside) + correction


def compositum_count(r, q, n, inside):
    a, e = gcd(n, 2**r), gcd(n, q)
    horizontal = max(0, a // 2 - 2)
    other = (e - 1) // 2 + int(n % 3 == 0 and q % 3 != 0)
    return maximal_real_count(q, n, inside) + n // a * ordinary_noncentral(a, inside) + n * horizontal * other


def twisted_count(m, q, n, inside):
    return compositum_count(m - 1, q, n, inside) + 2**(m - 3) * n * (gcd(n, q) - 1) * int(n % 2**m == 0)


if __name__ == '__main__':
    with (ROOT / 'data/exponent-four-subfields.csv').open() as f:
        fields = list(csv.DictReader(f))
    units = tuple(map(int, fields[0]['galois_subgroup'].split(';')))
    ids = {tuple(map(int, row['galois_subgroup'].split(';'))): int(row['id']) for row in fields}
    totals = defaultdict(Counter)
    with (ROOT / 'data/exponent-four-intersection-counts.csv').open() as f:
        for row in csv.DictReader(f):
            field, n, inside, multiplicity, points = map(int, row.values())
            totals[field][n, inside] += points

    for r in (2, 3, 4):
        d = 2**r
        for q in (3, 5, 15):
            group = tuple(u for u in units if u % d in (1, d - 1) and u % q in (1, q - 1))
            field = ids[group]
            for n in range(3, 241):
                if 240 % n == 0:
                    for inside in (0, 1):
                        assert compositum_count(r, q, n, inside) == totals[field][n, inside]
            print('compositum', r, q, field, 'verified')

    for m in (3, 4):
        d = 2**m
        h = 1 + d // 2
        for q in (3, 5, 15):
            group = tuple(u for u in units if (u % d, u % q) in ((1, 1), (d - 1, q - 1),
                                                                        (h, q - 1), (d - h, 1)))
            field = ids[group]
            for n in range(3, 241):
                if 240 % n == 0:
                    for inside in (0, 1):
                        assert twisted_count(m, q, n, inside) == totals[field][n, inside]
            print('twisted', m, q, field, 'verified')
