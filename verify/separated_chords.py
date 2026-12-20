#!/usr/bin/env python3
"""A uniform bound for circular separation under every Galois conjugation.

Use the exact rank-two Aoki-Shioda catalogue (Paper IV). Fix one chord
(0,x). Every nonparallel chord whose endpoints have the same arc-membership
profile is in an affine family or the exceptional catalogue. The graph of
these endpoint pairs, with parallel partners included, has finitely many
changes as x varies over Q/Z.
"""

import csv
from collections import defaultdict
from fractions import Fraction as F
from itertools import combinations, permutations
from math import ceil, floor
from pathlib import Path

from triangle_orbits import ALL_FAMILIES, units


def affine(slope, offset):
    return F(slope), F(offset) % 1


def complement(f):
    return affine(1 - f[0], -f[1])


def at(f, x):
    return (f[0] * x + f[1]) % 1


def coincidence(f, g):
    slope, offset = f[0] - g[0], f[1] - g[1]
    if not slope:
        return set()
    lo, hi = sorted((offset, offset + slope))
    return {(k - offset) / slope for k in range(ceil(lo), floor(hi) + 1)
            if 0 < (k - offset) / slope < 1}


def family_branches():
    edges = set()
    for (vx, vy, vz), (cx, cy, cz) in ALL_FAMILIES:
        assert vx > 0
        for k in range(vx):
            y = affine(F(vy, vx), F(vy, vx) * (k - cx) + cy)
            z = affine(F(vz, vx), F(vz, vx) * (k - cx) + cz)
            assert y != z
            edges.add(tuple(sorted((y, z))))
    return edges


def exceptional_edges(path):
    edges = defaultdict(set)
    with path.open() as f:
        rows = list(csv.DictReader(f))
    assert len(rows) == 101
    for row in rows:
        d = int(row['denominator'])
        c = [int(row[f'b{i}']) for i in range(4)]
        for u in units(d):
            for w, x, y, z in set(permutations(u * t % d for t in c)):
                first, second, third = F((w + x) % d, d), F(w, d), F(-z % d, d)
                assert len({F(0), first, second, third}) == 4
                edges[first].add(tuple(sorted((second, third))))
    return edges


def components(edges):
    adj = defaultdict(set)
    for y, z in edges:
        adj[y].add(z)
        adj[z].add(y)
    groups = []
    while adj:
        stack = [next(iter(adj))]
        seen = set(stack)
        while stack:
            y = stack.pop()
            for z in adj.pop(y) - seen:
                seen.add(z)
                stack.append(z)
        groups.append(seen)
    return groups


def partitions_at(x, branches, exceptional):
    """All nontrivial equivalence classes supported by a nonparallel edge."""
    edges = set(exceptional.get(x, ()))
    for f, g in branches:
        y, z = at(f, x), at(g, x)
        if len({F(0), x, y, z}) == 4:
            edges.add(tuple(sorted((y, z))))
    vertices = {y for edge in edges for y in edge}
    edges |= {tuple(sorted((y, (x - y) % 1))) for y in vertices}
    return components(edges)


def main():
    path = Path(__file__).resolve().parents[1] / 'data/fermat-exceptional-characters.csv'
    branches = family_branches()
    funcs = {f for edge in branches for f in edge}
    funcs |= {complement(f) for f in funcs}
    funcs |= {affine(0, 0), affine(1, 0)}
    special = set().union(*(coincidence(f, g) for f, g in combinations(funcs, 2)))
    exceptional = exceptional_edges(path)
    special |= set(exceptional)
    generic_edges = branches | {tuple(sorted((f, complement(f)))) for f in funcs
                                if f not in {affine(0, 0), affine(1, 0)}}
    assert all(affine(0, 0) not in edge and affine(1, 0) not in edge for edge in generic_edges)
    generic_max = max(map(len, components(generic_edges)))
    best = generic_max
    sizes = {}
    large = {}
    witnesses = []
    for x in sorted(special):
        groups = partitions_at(x, branches, exceptional)
        sizes[x] = max((len(g) for g in groups), default=2)
        large[x] = [g for g in groups if len(g)>6]
        for group in groups:
            if len(group) > best:
                best, witnesses = len(group), []
            if len(group) == best:
                witnesses.append((x, tuple(sorted(group))))
    print(f'{len(branches)} affine edge branches, {len(funcs)} affine vertex functions')
    print(f'{len(special)} special first-chord lengths; generic maximum {generic_max}')
    print(f'maximum class size = {best}; {len(witnesses)} exceptional witnesses')
    for x, group in witnesses[:1]:
        from math import lcm
        n = lcm(x.denominator, *(y.denominator for y in group))
        X = int(n * x)
        ys = [int(n * y) for y in group]
        profiles = {tuple(u * y % n < u * X % n for u in units(n)) for y in ys}
        assert len(profiles) == 1
        print(f'witness n={n}, x={X}: {ys}')
    assert generic_max == 6 and best == 34
    assert len(branches) == 32 and len(funcs) == 28 and len(special) == 479
    assert len(witnesses) == 2
    # Seven points in each colour would force every internal chord length
    # to lie in a finite set. A larger example would contain a seven-point
    # example, so rank seven suffices for the exclusion.
    r = 7
    good = {x for x, size in sizes.items() if size >= r}
    partitions = {x: [g for g in large[x] if len(g) >= r] for x in good}
    membership = {x: {v: i for i, group in enumerate(partitions[x]) for v in group}
                  for x in good}
    visited = 0

    def extend(a, candidates, groups):
        nonlocal visited
        visited += 1
        if len(a) == r:
            return a, tuple(sorted(groups[0])[:r])
        if len(a) + len(candidates) < r:
            return None
        for i, x in enumerate(candidates):
            if len(a) + len(candidates) - i < r:
                break
            refined = groups
            for y in a:
                classes = membership[(x - y) % 1]
                next_groups = []
                for group in refined:
                    parts = defaultdict(set)
                    for z in group:
                        key = classes.get((z - y) % 1)
                        if key is not None:
                            parts[key].add(z)
                    next_groups.extend(part for part in parts.values() if len(part) >= r)
                refined = next_groups
                if not refined:
                    break
            if refined:
                remaining = [y for y in candidates[i + 1:] if (y - x) % 1 in good]
                witness = extend(a + (x,), remaining, refined)
                if witness is not None:
                    return witness
        return None

    for x in sorted(good):
        candidates = sorted(y for y in good if y > x and (y - x) % 1 in good)
        assert extend((F(0), x), candidates, partitions[x]) is None
    assert len(good) == 138 and visited == 262
    print(f'Rank seven excluded: {len(good)} eligible lengths, {visited} search nodes')

    # Sharpness, checked directly by all Galois conjugates, independently
    # of the affine families and sporadic catalogue.
    n = 42
    A = (0, 1, 23, 27, 32, 40)
    B = (2, 6, 11, 19, 21, 22)
    for u in units(n):
        labels = [label for _, label in sorted([(u*x % n, 0) for x in A]
                                               + [(u*x % n, 1) for x in B])]
        assert sum(x != y for x, y in zip(labels, labels[1:] + labels[:1])) == 2
    print(f'Rank six attained: n={n}, A={A}, B={B}')



if __name__ == '__main__':
    main()
