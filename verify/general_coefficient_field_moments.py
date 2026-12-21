#!/usr/bin/env python3
"""Verify the general moment formula against all 54 exponent-four fields.

Field membership of a trapezoid uses only congruences, as established by the
chord-ratio theorem. The ordinary multiplicity distributions come from the
independent exact 240-gon computation in Paper XI.
"""
import csv
from collections import Counter, defaultdict
from itertools import combinations
from math import comb, gcd, lcm
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
N = 240
DIVISORS = [d for d in range(3, N+1) if N % d == 0]


def canonical(vertices, n):
    return min(tuple(sorted((x-a) % n for x in vertices)) for a in vertices)


def primitive_trapezoids(n):
    """Return each rotation class and the two base-gap integers."""
    shapes = {}
    for axis in range(2 if n % 2 == 0 else 1):
        pairs = [(j, (axis-j) % n) for j in range(n) if j < (axis-j) % n]
        for (a,b), (c,d) in combinations(pairs, 2):
            k, l = b-a, d-c
            if min(k,n-k) == min(l,n-l):
                continue
            if gcd(n,b-a,c-a,d-a) != 1:
                continue
            shape = canonical((a,b,c,d),n)
            shapes[shape] = (k,l)
    return list(shapes.values())


def sine_sign(u, k, d):
    # Choose an odd lift of the unit from modulus d to modulus 2d.
    if u % 2 == 0:
        u += d
    assert gcd(u,2*d) == 1
    image = u*k % (2*d)
    if image in (k, d-k):
        return 1
    if image in ((-k) % (2*d),d+k):
        return -1
    return 0


def includes_real_field(group,d):
    return all(u%d in (1%d,(-1)%d) for u in group)


def includes_trapezoid_field(group,d,k,l):
    for u in group:
        sign = sine_sign(u,k,d)
        if not sign or sign != sine_sign(u,l,d):
            return False
    return True


def read_fields():
    with (ROOT/'data/exponent-four-subfields.csv').open() as f:
        return {int(r['id']): tuple(map(int,r['galois_subgroup'].split(';'))) for r in csv.DictReader(f)}


def read_counts():
    counts = defaultdict(Counter)
    with (ROOT/'data/exponent-four-intersection-counts.csv').open() as f:
        for r in csv.DictReader(f):
            i,d,inside,k,points = map(int,r.values())
            if inside and d%2 == 0 and k == d//2:
                points -= 1
            if points:
                counts[i][d,inside,k] = points
    return counts


def primitive_moments(ordinary):
    max_k = max(k for d,inside,k in ordinary)
    result = Counter()
    for d in DIVISORS:
        for inside in (0,1):
            for j in range(2,max_k+1):
                moment = sum(comb(k,j)*ordinary[d,inside,k] for k in range(j,max_k+1))
                primitive = moment-sum(d//e*result[e,inside,j] for e in DIVISORS if e<d and d%e==0)
                assert primitive >= 0
                result[d,inside,j] = primitive
    return result,max_k


def verify():
    fields, counts = read_fields(), read_counts()
    full = next(i for i,h in fields.items() if h == (1,))
    primitive,max_k = primitive_moments(counts[full])
    shapes = {d: primitive_trapezoids(d) for d in DIVISORS}
    checked = 0
    for i, group in fields.items():
        ordinary = {d for d in DIVISORS if includes_real_field(group,d)}
        exceptional = {d: sum(includes_trapezoid_field(group,d,k,l) for k,l in shapes[d])
                       for d in DIVISORS if d not in ordinary}
        for n in DIVISORS:
            extra = n*sum(v for d,v in exceptional.items() if n%d==0)
            for inside in (0,1):
                moments = {j: sum(n//d*primitive[d,inside,j] for d in ordinary if n%d==0)
                           + (extra if j==2 else 0) for j in range(2,max_k+1)}
                for k in range(2,max_k+1):
                    expected = sum((-1)**(j-k)*comb(j,k)*moments[j] for j in range(k,max_k+1))
                    assert expected == counts[i][n,inside,k], (i,n,inside,k,expected,counts[i][n,inside,k])
                    checked += 1
    print(f'All {len(fields)} fields and {checked} noncentral multiplicity counts agree (max multiplicity {max_k}).')


if __name__ == '__main__':
    verify()
