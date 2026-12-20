#!/usr/bin/env python3
"""Complete rank-five separation classification using the rank-two catalogue."""

import argparse
import csv
from collections import Counter, defaultdict
from fractions import Fraction as F
from itertools import combinations
from math import ceil, floor
from pathlib import Path

from costas_separation import classify, conjugate, denominator, normalize, separated
from separated_chords import (affine, coincidence, complement, components,
                              exceptional_edges, family_branches, partitions_at, units)


def eligible_lengths(branches, exceptional):
    funcs = {f for edge in branches for f in edge}
    funcs |= {complement(f) for f in funcs} | {affine(0, 0), affine(1, 0)}
    special = set(exceptional) | set().union(*(coincidence(f, g) for f, g in combinations(funcs, 2)))
    generic_edges = branches | {tuple(sorted((f, complement(f)))) for f in funcs
                                if f not in {affine(0, 0), affine(1, 0)}}
    large = [group for group in components(generic_edges) if len(group) >= 5]
    assert large == [{affine(-1, 0), affine(0, F(1, 2)), affine(F(1, 2), F(1, 4)),
                      affine(F(1, 2), F(3, 4)), affine(1, F(1, 2)), affine(2, 0)}]
    assert len(special) == 479
    assert max(map(len, partitions_at(F(1, 2), branches, exceptional))) == 4
    # A five-element subset of the generic class must omit one of the
    # antipodal pair. In particular, it contains -x and 2x. Their chord
    # has length t = 3x mod 1. If t is generic, the first colour contains
    # 0, so -x + f(t) = 0 mod 1 for some generic endpoint function f.
    eligible = set(special)
    for k in range(3):
        eligible.update((t+k)/3 for t in special | {F(0)} if 0 < (t+k)/3 < 1)
        for slope, offset in large[0]:
            a, b = 3*slope-1, offset-slope*k
            assert a
            lower, upper = sorted((a*F(k, 3)+b, a*F(k+1, 3)+b))
            for j in range(ceil(lower), floor(upper)+1):
                x = (j-b)/a
                if F(k, 3) <= x < F(k+1, 3) and 0 < x < 1:
                    eligible.add(x)
    assert len(eligible) == 1463
    return eligible


def classify_rank_five(catalogue):
    branches = family_branches()
    exceptional = exceptional_edges(catalogue)
    partitions = {x: [g for g in partitions_at(x, branches, exceptional) if len(g) >= 5]
                  for x in eligible_lengths(branches, exceptional)}
    partitions = {x: groups for x, groups in partitions.items() if groups}
    good = set(partitions)
    membership = {x: {v: i for i, group in enumerate(groups) for v in group}
                  for x, groups in partitions.items()}
    results = set()
    visited = 0
    group_sizes = Counter()

    def extend(a, candidates, groups):
        nonlocal visited
        visited += 1
        if len(a) == 5:
            for group in groups:
                group_sizes[len(group)] += 1
                results.update((a, b) for b in combinations(sorted(group), 5))
            return
        for i, x in enumerate(candidates):
            if len(a) + len(candidates)-i < 5:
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
                    next_groups.extend(part for part in parts.values() if len(part) >= 5)
                refined = next_groups
                if not refined:
                    break
            if refined:
                remaining = [y for y in candidates[i+1:] if (y-x) % 1 in good]
                extend(a+(x,), remaining, refined)

    for x in sorted(good):
        candidates = sorted(y for y in good if y > x and (y-x) % 1 in good)
        extend((F(0), x), candidates, partitions[x])
    assert (len(good), visited, len(results), group_sizes) == (
        1462, 2687, 440, Counter({5: 80, 6: 60}))
    rotation_types = {normalize(a, b) for a, b in results}
    assert Counter(denominator(a,b) for a,b in rotation_types) == {
        20: 2, 24: 2, 30: 7, 42: 42, 60: 4}
    print(f'{len(good)} eligible lengths; {visited} nodes; '
          f'{len(results)} normalized ordered solutions; {len(rotation_types)} rotation types')
    return rotation_types


def stabilizer(a, b):
    colours = {frozenset(a), frozenset(b)}
    return sum({frozenset((x+t) % 1 for x in a),
                frozenset((x+t) % 1 for x in b)} == colours for t in a+b)


def describe(rotation_types, rank_six):
    orbit_of = {}
    for a,b in rotation_types:
        d = denominator(a,b)
        orbit = {conjugate(a,b,u) for u in units(d)}
        assert orbit <= rotation_types
        orbit_of[a,b] = min(orbit)
        assert separated(tuple(int(d*x) for x in a), tuple(int(d*x) for x in b), d)
    orbits = sorted(set(orbit_of.values()), key=lambda pair: (denominator(*pair), pair))
    assert Counter(denominator(*pair) for pair in orbits) == {20: 1, 24: 1, 30: 3, 42: 4, 60: 1}
    orbit_ids = {pair: i for i,pair in enumerate(orbits, 1)}

    deletions = {normalize(tuple(x for x in a if x != v), tuple(x for x in b if x != w))
                 for a,b in rank_six for v in a for w in b}
    assert deletions == {pair for pair in rotation_types if denominator(*pair) == 42}
    coeff = defaultdict(F)
    rows = []
    for a,b in sorted(rotation_types, key=lambda pair: (denominator(*pair), pair)):
        d = denominator(a,b)
        order = stabilizer(a,b)
        coeff[d] += F(1,order)
        rows.append([d, ';'.join(str(int(d*x)) for x in a),
                     ';'.join(str(int(d*x)) for x in b),
                     orbit_ids[orbit_of[a,b]], order, int((a,b) in deletions)])
    assert coeff == {20: 1, 24: 1, 30: 4, 42: 36, 60: 2}
    # In each n divisible by 42, there are n rank-six pairs with 36 deletions
    # apiece, and exactly 36*n distinct rank-five pairs of denominator 42.
    # Surjectivity of deletion and equality of counts give unique extension.
    print(f'{len(orbits)} Galois orbits; {len(deletions)} rank-six deletion types; coefficients {dict(coeff)}')
    return rows


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--output', type=Path, required=True)
    args = parser.parse_args()
    catalogue = Path(__file__).resolve().parents[1]/'data/fermat-exceptional-characters.csv'
    rows = describe(classify_rank_five(catalogue), classify(catalogue))
    with args.output.open('w', newline='') as f:
        writer = csv.writer(f, lineterminator='\n')
        writer.writerow(['denominator', 'colour_A', 'colour_B', 'galois_orbit',
                         'stabilizer_order', 'extends_to_rank_six'])
        writer.writerows(rows)


if __name__ == '__main__':
    main()
