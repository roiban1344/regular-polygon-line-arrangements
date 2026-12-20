#!/usr/bin/env python3
"""Complete rank-three and rank-four separation via affine congruences."""

import argparse
import csv
from bisect import bisect_right
from collections import Counter, defaultdict
from fractions import Fraction as F
from functools import cache
from itertools import combinations, product
from math import ceil, floor
from pathlib import Path

from costas_separation import conjugate, denominator, normalize, separated
from rank_five_separation import stabilizer
from separated_chords import (affine, coincidence, complement, components,
                              exceptional_edges, family_branches, partitions_at, units)
from triangle_orbits import ALL_FAMILIES, bezout

ZERO, IDENTITY = affine(0, 0), affine(1, 0)
HALF = affine(0, F(1, 2))


def add(f, g):
    return affine(f[0]+g[0], f[1]+g[1])


def sub(f, g):
    return affine(f[0]-g[0], f[1]-g[1])


def evaluate(f, x):
    return (f[0]*x+f[1]) % 1


def congruence(f, g):
    """Solutions of f(x)=g(x) mod 1 on [0,1]; None means identically."""
    slope, offset = sub(f, g)
    if slope == 0:
        return None if offset == 0 else set()
    lower, upper = sorted((offset, offset+slope))
    return {(k-offset)/slope for k in range(ceil(lower), floor(upper)+1)}


def solve(equations):
    """Intersect affine congruences to zero on [0,1]."""
    result = None
    for f in equations:
        roots = congruence(f, ZERO)
        if roots is not None:
            result = roots if result is None else result & roots
            if not result:
                break
    return result


def family_member(a, b):
    """The rank-three family, up to rotation: A={0,t,1/2-t}, B=A+1/2."""
    return ({(x+F(1, 2)) % 1 for x in a} == set(b)
            and any((sum(a)-3*x) % 1 == F(1, 2) for x in a))


def symbolic_family_member(a, b):
    total = ZERO
    for f in a:
        total = add(total, f)
    return ({add(f, HALF) for f in a} == set(b)
            and any(sub(total, affine(3*f[0], 3*f[1])) == HALF for f in a))


def line_equations(point, direction, offset):
    """Affine congruences for membership in c+v(Q/Z), with v primitive."""
    u = bezout(direction)
    slope = sum(k*p[0] for k, p in zip(u, point))
    shift = sum(k*(p[1]-c) for k,p,c in zip(u,point,offset))
    return [affine(p[0]-v*slope, p[1]-c-v*shift)
            for p,v,c in zip(point,direction,offset)]


class Catalogue:
    def __init__(self, path):
        self.branches = family_branches()
        self.exceptional = exceptional_edges(path)
        funcs = {f for edge in self.branches for f in edge}
        funcs |= {complement(f) for f in funcs} | {ZERO, IDENTITY}
        self.special = set(self.exceptional) | set().union(
            *(coincidence(f,g) for f,g in combinations(funcs,2)))
        edges = self.branches | {tuple(sorted((f,complement(f)))) for f in funcs
                                 if f not in {ZERO, IDENTITY}}
        self.generic = sorted((sorted(g) for g in components(edges)),
                              key=lambda g: (-len(g),g))
        assert len(self.special) == 479
        assert [len(g) for g in self.generic] == [6,4,4,4,4,4]

    @cache
    def classes(self, x, rank):
        return [g for g in partitions_at(x,self.branches,self.exceptional) if len(g)>=rank]

    def noncrossing_parameters(self, a, b):
        """Parameters where the two chords never cross under Galois action.

        Coincident endpoints may be included here and are removed from final
        configurations. None denotes an entire affine line of parameters.
        """
        a1,a2 = a
        point = x,y,z = tuple(sub(p,a1) for p in (a2,*b))
        # Parallel chords, and the 32 affine circles of nonparallel pairs.
        result = solve([sub(add(y,z),x)])
        if result is None:
            return None
        for direction,offset in ALL_FAMILIES:
            roots = solve(line_equations(point,direction,offset))
            if roots is None:
                return None
            result.update(roots)
        # The remaining pairs are the finite exceptional catalogue.
        if x[0]:
            for length,edges in self.exceptional.items():
                for t in congruence(x,affine(0,length)):
                    if tuple(sorted((evaluate(y,t),evaluate(z,t)))) in edges:
                        result.add(t)
        else:
            for edge in self.exceptional.get(x[1],()):
                for v,w in (edge,edge[::-1]):
                    roots = solve([sub(y,affine(0,v)),sub(z,affine(0,w))])
                    if roots is None:
                        return None
                    result.update(roots)
        return result

    def complete_first_colour(self, x, b, rank):
        """All completions of (0,x) with the given second colour."""
        if len(set(b) | {F(0),x}) != rank+2:
            return set()
        candidates = []
        for i,(y,z) in enumerate(combinations(b,2)):
            groups = [{(y+w) % 1 for w in g} for g in self.classes((z-y)%1,rank)]
            groups = [g for g in groups if {F(0),x} <= g]
            if i == 0:
                candidates = groups
            else:
                candidates = [c & g for c in candidates for g in groups if len(c & g)>=rank]
            if not candidates:
                return set()
        return {normalize((F(0),x,*extras),b)
                for c in candidates for extras in combinations(sorted(c-{F(0),x}),rank-2)}

    def generic_chords(self, rank):
        """Classify configurations with a chord outside the 479 special lengths."""
        results = set()
        stats = Counter()
        for group in self.generic:
            for b in combinations(group,rank):
                # A group of size at least three has at most two members
                # of each slope. Choose a nonconstant difference, minimizing
                # the number of preimages of the special lengths.
                y,z = min((pair for pair in combinations(b,2) if pair[0][0]!=pair[1][0]),
                          key=lambda pair: abs(pair[0][0]-pair[1][0]))
                slope,offset = z[0]-y[0],z[1]-y[1]
                assert slope>0
                tests = set()
                for length in self.special | {F(0)}:
                    tests.update(congruence(affine(slope,offset),affine(0,length)))
                # Write t=z-y-k, where k=floor(z-y) before reducing modulo 1.
                # It suffices to use all branches that may occur for 0<x<1.
                for k in range(floor(offset),floor(slope+offset)+1):
                    for g in self.generic:
                        if len(g)<rank:
                            continue
                        c = sorted({affine(y[0]+s*slope,y[1]+s*(offset-k)+h) for s,h in g})
                        for f,h in product(c,repeat=2):
                            if f==h:
                                continue
                            roots = solve([f,sub(h,IDENTITY)])
                            if roots is not None:
                                tests.update(roots)
                                continue
                            # Both 0 and x occur identically. Choose the other
                            # vertices of A as affine functions.
                            for extras in combinations([p for p in c if p not in (f,h)],rank-2):
                                a = (ZERO,IDENTITY,*extras)
                                if len(set(a+b)) != 2*rank:
                                    continue
                                stats['candidate lines'] += 1
                                # One nonidentical chord-pair constraint is
                                # sufficient to reduce the remaining case to
                                # a finite set of rational parameters.
                                for ap,bp in product(combinations(a,2),combinations(b,2)):
                                    roots = self.noncrossing_parameters(ap,bp)
                                    if roots is not None:
                                        tests.update(roots)
                                        break
                                else:
                                    assert rank==3 and symbolic_family_member(a,b)
                                    stats['family lines'] += 1
                stats['tested parameters'] += len(tests)
                for x in tests-self.special-{F(0),F(1)}:
                    results.update(self.complete_first_colour(x,tuple(evaluate(f,x) for f in b),rank))
        expected = {3: (193,7,14440,48), 4: (114,0,5780,0)}
        assert (stats['candidate lines'],stats['family lines'],stats['tested parameters'],
                len(results)) == expected[rank]
        assert all(rank==3 and family_member(*p) for p in results)
        print(f'rank {rank}, generic first chord: {dict(stats)}, {len(results)} finite types')
        # Every rank-three configuration found here lies in the explicit
        # family; every rank-four configuration has all chord lengths special.

    def special_chords(self, rank):
        """Classify configurations whose internal chords all have special lengths."""
        partitions = {x: self.classes(x,rank) for x in self.special}
        partitions = {x:g for x,g in partitions.items() if g}
        good = set(partitions)
        membership = {x:{v:i for i,g in enumerate(groups) for v in g}
                      for x,groups in partitions.items()}
        results = set()
        visited = 0

        def extend(a,candidates,groups):
            nonlocal visited
            visited += 1
            if len(a)==rank:
                for g in groups:
                    for b in combinations(sorted(g),rank):
                        if all((z-y)%1 in good for y,z in combinations(b,2)):
                            results.add((a,b))
                return
            for i,x in enumerate(candidates):
                if len(a)+len(candidates)-i<rank:
                    break
                refined = groups
                for y in a:
                    classes = membership[(x-y)%1]
                    next_groups = []
                    for g in refined:
                        pieces = defaultdict(set)
                        for z in g:
                            key = classes.get((z-y)%1)
                            if key is not None:
                                pieces[key].add(z)
                        next_groups.extend(p for p in pieces.values() if len(p)>=rank)
                    refined = next_groups
                    if not refined:
                        break
                if refined:
                    extend(a+(x,),[y for y in candidates[i+1:] if (y-x)%1 in good],refined)

        for x in sorted(good):
            extend((F(0),x),sorted(y for y in good if y>x and (y-x)%1 in good),partitions[x])
        assert (len(good),visited,len(results)) == {3:(479,3482,21831),4:(479,3368,4624)}[rank]
        types = {normalize(a,b) for a,b in results}
        if rank==3:
            types = {p for p in types if not family_member(*p)}
        assert len(types)=={3:3590,4:639}[rank]
        print(f'rank {rank}, special chords: {visited} nodes, {len(results)} ordered types, '
              f'{len(types)} finite types outside the rank-three family')
        return types


def read_types(path):
    with path.open() as f:
        return {tuple(tuple(F(int(x),int(row['denominator'])) for x in row[col].split(';'))
                      for col in ('colour_A','colour_B')) for row in csv.DictReader(f)}


def extension_profiles(parents, rank):
    """Number of parent configurations containing a fixed child, by parent degree."""
    extensions = defaultdict(Counter)
    for a,b in parents:
        d,h = denominator(a,b),stabilizer(a,b)
        for c,e in product(combinations(a,rank),combinations(b,rank)):
            child = normalize(c,e)
            extensions[child][d] += F(stabilizer(*child),h)
    assert all(num.denominator==1 for counts in extensions.values() for num in counts.values())
    return extensions


def catalogue_rows(types, extensions, maximal):
    orbit_of = {}
    coeff = Counter()
    for a,b in types:
        d = denominator(a,b)
        orbit = {conjugate(a,b,u) for u in units(d)}
        assert orbit <= types
        orbit_of[a,b] = min(orbit)
        assert separated(tuple(int(d*x) for x in a),tuple(int(d*x) for x in b),d)
        coeff[d] += F(1,stabilizer(a,b))
    orbits = sorted(set(orbit_of.values()),key=lambda p: (denominator(*p),p))
    ids = {p:i for i,p in enumerate(orbits,1)}
    rows = []
    for a,b in sorted(types,key=lambda p:(denominator(*p),p)):
        d = denominator(a,b)
        profile = ';'.join(f'{k}:{int(v)}' for k,v in sorted(extensions.get((a,b),{}).items()))
        rows.append([d,*(';'.join(str(int(d*x)) for x in c) for c in (a,b)),
                     ids[orbit_of[a,b]],stabilizer(a,b),profile,int((a,b) in maximal)])
    print(f'{len(types)} types, {len(orbits)} Galois orbits; coefficients {dict(sorted(coeff.items()))}')
    return rows,orbits,coeff


def write_csv(path,rows):
    with path.open('w',newline='') as f:
        writer = csv.writer(f,lineterminator='\n')
        writer.writerow(['denominator','colour_A','colour_B','galois_orbit',
                         'stabilizer_order','next_rank_extensions_by_denominator','extends_to_rank_six'])
        writer.writerows(rows)


def normalize_int(a, b, n):
    return min((tuple(sorted((x-z)%n for x in A)), tuple(sorted((x-z)%n for x in B)))
               for A,B in ((a,b),(b,a)) for z in A)


def direct_polygon_types(n, rank):
    """Independent small-polygon test using circular gaps of each conjugate."""
    out = set()
    vertices = set(range(n))
    tables = {u: tuple(u*x%n for x in range(n)) for u in units(n)}
    for extra in combinations(range(1,n),rank-1):
        a = (0,*extra)
        groups = [vertices-set(a)]
        for values in tables.values():
            cuts = sorted(values[x] for x in a)
            refined = []
            for group in groups:
                gaps = defaultdict(set)
                for x in group:
                    gaps[bisect_right(cuts,values[x])%rank].add(x)
                refined.extend(g for g in gaps.values() if len(g)>=rank)
            groups = refined
            if not groups:
                break
        for group in groups:
            out.update(normalize_int(a,b,n) for b in combinations(sorted(group),rank))
    return out


def check_polygons(types, rank, degrees):
    for n in degrees:
        expected = {normalize_int(tuple(int(n*x) for x in a),tuple(int(n*x) for x in b),n)
                    for a,b in types if n%denominator(a,b)==0}
        if rank==3 and n%2==0:
            family = set()
            for t in range(n):
                a = (0,t,(n//2-t)%n)
                b = tuple((x+n//2)%n for x in a)
                if len(set(a+b)) == 6:
                    family.add(normalize_int(a,b,n))
            count = sum(F(n,stabilizer(tuple(F(x,n) for x in a),
                                       tuple(F(x,n) for x in b))) for a,b in family)
            assert count == F(n*(n-2-2*(n%4==0)-2*(n%6==0)),4)
            expected.update(family)
        assert expected == direct_polygon_types(n,rank), (n,rank)
        print(f'direct polygon check: n={n}, rank={rank}, {len(expected)} rotation types')


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--output-dir',type=Path,required=True)
    parser.add_argument('--check-polygons', type=int, nargs='*', default=[])
    args = parser.parse_args()
    args.output_dir.mkdir(parents=True,exist_ok=True)
    data = Path(__file__).resolve().parents[1]/'data'
    catalogue = Catalogue(data/'fermat-exceptional-characters.csv')
    catalogue.generic_chords(3)
    rank_three = catalogue.special_chords(3)
    catalogue.generic_chords(4)
    rank_four = catalogue.special_chords(4)
    rank_five = read_types(data/'separated-rank-five-types.csv')
    rank_six = read_types(data/'separated-rank-six-types.csv')
    ext3 = extension_profiles(rank_four,3)
    ext4 = extension_profiles(rank_five,4)
    maximal3 = extension_profiles(rank_six,3)
    maximal4 = extension_profiles(rank_six,4)
    assert all(p in rank_three or family_member(*p) for p in ext3)
    assert set(ext4) <= rank_four
    assert len(ext3)==2602 and len(ext4)==463
    assert len(maximal3)==420 and len(maximal4)==240
    assert Counter(denominator(*p) for p in maximal3)=={21:2,42:418}
    assert set(maximal4)=={p for p in ext4 if denominator(*p)==42}
    assert all(counts=={42:1} for counts in (*maximal3.values(),*maximal4.values()))
    assert all(ext4[p]=={42:4} for p in maximal4)
    family_extensions = {p for p in ext3 if family_member(*p)}
    assert len(family_extensions)==55
    extension_coeff = Counter()
    for child,counts in ext4.items():
        for d,num in counts.items():
            extension_coeff[denominator(*child),d,int(num)] += F(1,stabilizer(*child))
    assert extension_coeff == {
        (10,20,2):F(1,2), (12,24,2):F(1,2), (20,20,1):24, (24,24,1):24,
        (30,30,1):88, (30,30,2):6, (30,60,2):1, (42,42,4):225, (60,60,1):48}


    rows3,orbits3,coeff3 = catalogue_rows(rank_three,ext3,maximal3)
    rows4,orbits4,coeff4 = catalogue_rows(rank_four,ext4,maximal4)
    family_rows,_,_ = catalogue_rows(family_extensions,ext3,maximal3)
    assert len(orbits3)==421 and len(orbits4)==101
    assert coeff3 == {10:7,12:39,14:19,15:6,18:117,20:182,21:2,24:258,
                      30:726,36:6,42:1177,60:972,78:4,90:12,120:8}
    assert coeff4 == {10:F(1,2),12:F(5,2),14:1,18:6,20:35,24:41,
                      30:138,42:264,60:90}
    write_csv(args.output_dir/'separated-rank-three-exceptional-types.csv',rows3)
    write_csv(args.output_dir/'separated-rank-three-family-extensions.csv',family_rows)
    write_csv(args.output_dir/'separated-rank-four-types.csv',rows4)
    check_polygons(rank_three,3,args.check_polygons)
    check_polygons(rank_four,4,args.check_polygons)


if __name__=='__main__':
    main()
