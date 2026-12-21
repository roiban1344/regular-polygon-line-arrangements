#!/usr/bin/env python3
"""Independent comparisons of Paper XI with previous intersection counts."""
import csv
import sys
from collections import Counter, defaultdict
from math import gcd, lcm, prod
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from all_polygon_counts import I_PR, X


def ordinary_noncentral(n, inside):
    if n < 3:
        return 0
    return I_PR(n) - int(n % 2 == 0) if inside else X(n)


def horizontal(n):
    return n // 2 - 1 - int(n % 4 == 0) if n % 2 == 0 else 0


def comp(factors, n, inside):
    factors = list(factors)
    if all(f % 3 for f in factors):
        factors.append(3)
    sizes = [gcd(n, lcm(2, f)) for f in factors]
    h = [horizontal(d) for d in sizes]
    mixed = sum(h_i * h_j for i, h_i in enumerate(h) for h_j in h[i + 1:])
    return int(inside and n % 2 == 0) + sum(n // d * ordinary_noncentral(d, inside) for d in sizes) + n * mixed // 2


def twisted(m, a, b, n, inside):
    return comp((2**(m-1)*a, b), n, inside) + 2**(m-3)*n*gcd(n,a)*(gcd(n,b)-1)*int(n%2**m == 0)


if __name__ == '__main__':
    old = defaultdict(Counter)
    with (ROOT / 'data/prime-component-composition-counts.csv').open() as f:
        for row in csv.DictReader(f):
            a,b,n,inside,k,points = map(int,row.values())
            old[a,b,n][inside] += points
    for (a,b,n), values in old.items():
        for inside in (0,1):
            assert comp((a,b),n,inside) == values[inside]
    bicubic = Counter()
    with (ROOT / 'data/bicubic-cyclotomic-intersection-counts.csv').open() as f:
        for row in csv.DictReader(f):
            n,inside,k,points = map(int,row.values())
            bicubic[n,inside] += points
    for (n,inside), points in bicubic.items():
        assert comp((7,9),n,inside) == points

    totals = defaultdict(Counter)
    with (ROOT / 'data/exponent-four-intersection-counts.csv').open() as f:
        for row in csv.DictReader(f):
            field,n,inside,k,points = map(int,row.values())
            totals[field][n,inside] += points
    with (ROOT / 'data/exponent-four-subfields.csv').open() as f:
        fields = list(csv.DictReader(f))
    # All index-two subfields of E_240, including the cases with a nontrivial fixed odd factor.
    verified = 0
    for row in fields:
        if row['degree'] != '16':
            continue
        u = int(row['galois_subgroup'].split(';')[1])
        if u%16 not in (1,9):
            u = 240-u
        assert u%16 in (1,9)
        a = prod(p for p in (3,5) if u%p == 1)
        b = prod(p for p in (3,5) if u%p == p-1)
        for n in range(3,241):
            if 240%n:
                continue
            for inside in (0,1):
                expected = twisted(4,a,b,n,inside) if u%16 == 9 else comp((16*a,b),n,inside)
                assert expected == totals[int(row['id'])][n,inside]
        verified += 1
    assert verified == 7
    print('Verified the prior prime-component and bicubic data and all seven index-two subfields of E_240.')
