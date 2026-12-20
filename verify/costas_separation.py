#!/usr/bin/env python3
"""Complete rank-six separation classification and the Welch--Ruzsa construction."""

import argparse
import csv
from collections import Counter, defaultdict
from fractions import Fraction as F
from itertools import combinations
from math import gcd, lcm
from pathlib import Path

from separated_chords import (affine, coincidence, complement, components,
                              exceptional_edges, family_branches, partitions_at, units)


def normalize(a, b):
    """Normalize by rotation and colour exchange, with the first colour containing 0."""
    return min((tuple(sorted((x-z) % 1 for x in A)), tuple(sorted((x-z) % 1 for x in B)))
               for A, B in ((a, b), (b, a)) for z in A)


def denominator(a, b):
    return lcm(*(x.denominator for x in a+b))


def conjugate(a, b, u):
    return normalize(tuple(u*x % 1 for x in a), tuple(u*x % 1 for x in b))


def separated(a, b, n):
    for u in units(n):
        word = [colour for _, colour in sorted([(u*x % n, 0) for x in a]
                                              + [(u*x % n, 1) for x in b])]
        if sum(x != y for x, y in zip(word, word[1:] + word[:1])) != 2:
            return False
    return True


def classify(catalogue):
    branches = family_branches()
    funcs = {f for edge in branches for f in edge}
    funcs |= {complement(f) for f in funcs} | {affine(0, 0), affine(1, 0)}
    exceptional = exceptional_edges(catalogue)
    special = set(exceptional) | set().union(*(coincidence(f, g) for f, g in combinations(funcs, 2)))
    generic_edges = branches | {tuple(sorted((f, complement(f)))) for f in funcs
                                if f not in {affine(0, 0), affine(1, 0)}}
    large = [group for group in components(generic_edges) if len(group) >= 6]
    assert large == [{affine(-1, 0), affine(0, F(1, 2)), affine(F(1, 2), F(1, 4)),
                      affine(F(1, 2), F(3, 4)), affine(1, F(1, 2)), affine(2, 0)}]
    # The unique generic class contains a diameter, for which all classes have
    # cardinality at most four. Thus every chord in rank six has special length.
    assert max(map(len, partitions_at(F(1, 2), branches, exceptional))) == 4
    partitions = {x: [g for g in partitions_at(x, branches, exceptional) if len(g) >= 6]
                  for x in special}
    partitions = {x: groups for x, groups in partitions.items() if groups}
    good = set(partitions)
    membership = {x: {v: i for i, group in enumerate(groups) for v in group}
                  for x, groups in partitions.items()}
    visited = 0
    results = set()
    group_sizes = Counter()

    def extend(a, candidates, groups):
        nonlocal visited
        visited += 1
        if len(a) == 6:
            for group in groups:
                group_sizes[len(group)] += 1
                results.update((a, b) for b in combinations(sorted(group), 6))
            return
        for i, x in enumerate(candidates):
            if len(a) + len(candidates) - i < 6:
                break
            refined = groups
            for y in a:
                classes = membership[(x-y) % 1]
                next_groups = []
                for group in refined:
                    parts = defaultdict(set)
                    for z in group:
                        key = classes.get((z-y) % 1)
                        if key is not None:
                            parts[key].add(z)
                    next_groups.extend(part for part in parts.values() if len(part) >= 6)
                refined = next_groups
                if not refined:
                    break
            if refined:
                remaining = [y for y in candidates[i+1:] if (y-x) % 1 in good]
                extend(a+(x,), remaining, refined)

    for x in sorted(good):
        candidates = sorted(y for y in good if y > x and (y-x) % 1 in good)
        extend((F(0), x), candidates, partitions[x])
    assert (len(good), visited, len(results), group_sizes) == (478, 1003, 12, Counter({6: 12}))
    rotation_types = sorted({normalize(a,b) for a,b in results})
    assert len(rotation_types) == 2
    for a,b in rotation_types:
        assert denominator(a,b) == 42
        assert {(x+F(1,2)) % 1 for x in a} == set(b)
        assert separated([int(42*x) for x in a], [int(42*x) for x in b], 42)
    assert {conjugate(*rotation_types[0], u) for u in units(42)} == set(rotation_types)
    print(f'{len(special)} exceptional lengths; {len(good)} eligible; {visited} nodes; '
          f'{len(results)} normalized ordered solutions; {len(rotation_types)} rotation types')
    return rotation_types


def welch(p, g):
    m = p-1
    n = p*m
    assert len({pow(g,j,p) for j in range(m)}) == m
    return tuple(sorted((j + m*((j-pow(g,j,p)) % p)) % n for j in range(m)))


def check_welch(rotation_types):
    for p,g in [(3,2),(5,2),(7,3)]:
        m,n = p-1,p*(p-1)
        A = welch(p,g)
        B = tuple((a+n//2)%n for a in A)
        diff = Counter((a-b)%n for a in A for b in A if a != b)
        assert diff == Counter({k:1 for k in range(1,n) if k%m and k%p})
        assert separated(A,B,n)
        for u in units(n):
            values = sorted(u*x % n for x in A)
            assert max((y-x)%n for x,y in zip(values,values[1:]+values[:1])) == (5 if p==3 else n//2+1)
        if p==7:
            assert {normalize(tuple(F(u*a,n)%1 for a in A),tuple(F(u*b,n)%1 for b in B))
                    for u in units(n)} == set(rotation_types)
        print(f'p={p}, n={n}, Welch graph A={A}')


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument('--output', type=Path, required=True)
    args = p.parse_args()
    catalogue = Path(__file__).resolve().parents[1]/'data/fermat-exceptional-characters.csv'
    types = classify(catalogue)
    check_welch(types)
    with args.output.open('w', newline='') as f:
        writer = csv.writer(f, lineterminator='\n')
        writer.writerow(['denominator','colour_A','colour_B','galois_orbit'])
        for a,b in types:
            writer.writerow([42,';'.join(str(int(42*x)) for x in a),
                             ';'.join(str(int(42*x)) for x in b),1])


if __name__ == '__main__':
    main()
