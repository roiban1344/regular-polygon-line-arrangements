#!/usr/bin/env python3
"""Asymmetric total separation, using the complete balanced catalogues."""

import argparse
import csv
from bisect import bisect_right
from collections import Counter, defaultdict
from fractions import Fraction as F
from itertools import combinations
from math import comb, lcm
from pathlib import Path

from costas_separation import denominator, separated
from lower_rank_separation import Catalogue, read_types
from rank_five_separation import stabilizer
from separated_chords import units


def normalize(a, b):
    """Rotate with the smaller colour containing zero; preserve colour sizes."""
    return min((tuple(sorted((x-z)%1 for x in a)),tuple(sorted((x-z)%1 for x in b)))
               for z in a)


def conjugate(a, b, u):
    return normalize(tuple(u*x%1 for x in a),tuple(u*x%1 for x in b))


def complete_larger_colour(catalogue, a, b):
    """Find the unique maximal extension of B while fixing A."""
    n = len(a)
    classes = []
    for y,z in combinations(a,2):
        containing = [g for g in catalogue.classes((z-y)%1,n)
                      if {(w-y)%1 for w in b} <= g]
        assert len(containing)==1
        classes.append({(y+w)%1 for w in containing[0]})
    return tuple(sorted(set.intersection(*classes)))


def asymmetric_types(catalogue, balanced, rank):
    maximal = set()
    for a,b in balanced:
        for A,B in ((a,b),(b,a)):
            extension = complete_larger_colour(catalogue,A,B)
            if len(extension)>rank:
                maximal.add(normalize(A,extension))
    types = defaultdict(set)
    for a,b in maximal:
        for size in range(rank+1,len(b)+1):
            types[size].update(normalize(a,subset) for subset in combinations(b,size))
    return maximal,types


def orbit_representative(pair):
    return min(conjugate(*pair,u) for u in units(denominator(*pair)))


def lower_rank_coefficients(catalogue, data):
    names = {3:'three-exceptional',4:'four',5:'five',6:'six'}
    expected_sizes = {
        3:{4:(4532,486),5:(2592,280),6:(1178,133),7:(392,49),8:(85,13),9:(9,2)},
        4:{5:(288,35),6:(38,7)},5:{6:(12,1)},6:{},
    }
    expected_maximal = {3:{4:338,5:130,6:58,7:36,8:4,9:9},4:{5:60,6:38},5:{6:12},6:{}}
    coeff = Counter()
    rows = []
    summary = {}
    for rank,name in names.items():
        balanced = read_types(data/f'separated-rank-{name}-types.csv')
        maximal,all_types = asymmetric_types(catalogue,balanced,rank)
        assert Counter(len(b) for a,b in maximal)==expected_maximal[rank]
        ids = sorted({orbit_representative(pair) for pair in maximal},
                     key=lambda p:(len(p[1]),denominator(*p),p))
        orbit_ids = {p:i+1 for i,p in enumerate(ids)}
        for a,b in sorted(maximal,key=lambda p:(len(p[1]),denominator(*p),p)):
            d = denominator(a,b)
            A,B = tuple(int(d*x) for x in a),tuple(int(d*x) for x in b)
            assert separated(A,B,d)
            assert all(conjugate(a,b,u) in maximal for u in units(d))
            rows.append([rank,len(b),d,';'.join(map(str,A)),';'.join(map(str,B)),
                         orbit_ids[orbit_representative((a,b))],stabilizer(a,b)])
        found = {}
        for size,types in sorted(all_types.items()):
            orbits = {orbit_representative(pair) for pair in types}
            found[size] = (len(types),len(orbits))
            for a,b in types:
                d = denominator(a,b)
                coeff[rank,size,d] += F(1,stabilizer(a,b))
        assert found==expected_sizes[rank]
        summary[rank] = found
        print(f'smaller size {rank}: maximal {dict(sorted(expected_maximal[rank].items()))}; '
              f'types and orbits {found}')
    assert {d:v for (r,s,d),v in coeff.items() if r==3 and s==9}=={60:9}
    assert {d:v for (r,s,d),v in coeff.items() if r==4 and s==6}=={20:1,24:1,30:4,42:30,60:2}
    assert {d:v for (r,s,d),v in coeff.items() if r==5 and s==6}=={42:12}
    return coeff,rows,summary


def subset_degrees(length, vertices):
    """Multiplicity of subsets by size and lcm of endpoint denominators."""
    terms = Counter({(length.denominator,0):1})
    for y in vertices:
        refined = Counter(terms)
        for (d,s),num in terms.items():
            refined[lcm(d,y.denominator),s+1] += num
        terms = refined
    return {key:num for key,num in terms.items() if key[1]>=3}


def choose(n,k):
    return comb(n,k) if 0<=k<=n else 0


def verify_generic_totals(catalogue):
    """Tabulate the four- and six-member formal classes for n mod 12."""
    for n in range(12,24):
        classes = Counter()
        for k in range(1,n):
            for group in catalogue.generic:
                c = sum((s*k+t*n).denominator==1 for s,t in group)
                if c>=3:
                    classes[c]+=1
        d2,d3,d4,d6 = (int(n%d==0) for d in (2,3,4,6))
        assert classes == Counter({
            4: F(n)*(F(3,2)*d2+d3)-2*d2+d4-d3-3*d6,
            6: F(n,2)*d2-d4})
        # The same table of k residues repeats when n increases by 12.
        # The displayed linear terms must match the increments.
        increment = Counter()
        for k in range(12):
            for group in catalogue.generic:
                c = sum((s*k+t*n).denominator==1 for s,t in group)
                if c>=3:
                    increment[c]+=1
        assert increment == Counter({4:18*d2+12*d3,6:6*d2})


def rank_two_coefficients(catalogue):
    # The generic formal functions are evaluated at all first-chord lengths.
    # For each special length, subtract their formal subset counts (including
    # any coincident functions) and add the true equivalence classes.
    verify_generic_totals(catalogue)
    large = [(x,g) for x in catalogue.special for g in catalogue.classes(x,3) if len(g)>18]
    assert {(x,len(g)) for x,g in large} == {(F(1,6),34),(F(5,6),34)}
    assert len(large)==2
    expected = {F(a,d) for d in (2,3,4,5,9,6,12,18,24,30,60)
                for a in units(d)
                if (d in (2,3,4,5) or (d==9 and a%3==2) or (d%6==0 and a%6==5))}
    assert len(expected)==34
    assert next(g for x,g in large if x==F(1,6)) == expected
    assert next(g for x,g in large if x==F(5,6)) == {(-x)%1 for x in expected}
    assert max(len(g) for x in catalogue.special for g in catalogue.classes(x,3) if len(g)<=18)==18
    corrections = Counter()
    for x in catalogue.special:
        generic = [[(s*x+t)%1 for s,t in G] for G in catalogue.generic]
        for sign,groups in ((1,catalogue.classes(x,3)),(-1,generic)):
            for group in groups:
                for (d,s),num in subset_degrees(x,group).items():
                    corrections[2,s,d] += F(sign*num,2)
    # Remove the constant terms of the generic baseline, leaving the purely
    # quadratic term in C_{2,s}(n) and the divisor sum times n.
    constant4 = {2:-2,3:-1,4:1,6:-3}
    constant6 = {4:-1}
    for s in range(3,7):
        for d,num in constant4.items():
            corrections[2,s,d] += F(num*choose(4,s),2)
        for d,num in constant6.items():
            corrections[2,s,d] += F(num*choose(6,s),2)
    corrections = Counter({k:v for k,v in corrections.items() if v})
    assert {d:v for (r,s,d),v in corrections.items() if s==34}=={360:1}
    assert {d:v for (r,s,d),v in corrections.items() if s==33}=={360:34}
    assert all({d:v for (r,t,d),v in corrections.items() if t==s}=={360:comb(34,s)}
               for s in range(31,35))
    assert max(s for r,s,d in corrections)==34
    print(f'smaller size 2: {len(corrections)} divisor coefficients, '
          f'{len({d for r,s,d in corrections})} denominators')
    return corrections


def formula(coeff, n, r, s):
    value = sum(v for (a,b,d),v in coeff.items() if (a,b)==(r,s) and n%d==0)
    if r==2:
        value += F(n,4)*((3*choose(4,s)+choose(6,s))*(n%2==0)
                         +2*choose(4,s)*(n%3==0))
    return n*value


def direct_counts(n, r):
    """Independent enumeration of the common circular gaps of each A."""
    counts = Counter()
    vertices = set(range(n))
    tables = {u:tuple(u*x%n for x in range(n)) for u in units(n)}
    for extra in combinations(range(1,n),r-1):
        a = (0,*extra)
        groups = [vertices-set(a)]
        for values in tables.values():
            cuts = sorted(values[x] for x in a)
            refined = []
            for group in groups:
                gaps = defaultdict(set)
                for x in group:
                    gaps[bisect_right(cuts,values[x])%r].add(x)
                refined.extend(g for g in gaps.values() if len(g)>r)
            groups = refined
            if not groups:
                break
        for g in groups:
            counts.update({s:comb(len(g),s) for s in range(r+1,len(g)+1)})
    # A has r choices of distinguished vertex; the first is fixed to zero.
    return Counter({s:F(n*num,r) for s,num in counts.items()})


def check_counts(coeff):
    for r,degrees in ((2,(10,12,15,20,21,24,30,42,60,120,360)),
                      (3,(10,12,15,20,21,24,30,42,60)),
                      (4,(10,12,20,24,30,42,60)),(5,(20,30,42))):
        for n in degrees:
            actual = direct_counts(n,r)
            expected = {s:formula(coeff,n,r,s) for s in range(r+1,35)}
            assert actual==Counter({s:num for s,num in expected.items() if num}), (n,r)
        print(f'independent gap counts for smaller size {r}: {degrees}')


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--output-dir',type=Path,required=True)
    parser.add_argument('--check-polygons',action='store_true')
    args = parser.parse_args()
    args.output_dir.mkdir(parents=True,exist_ok=True)
    data = Path(__file__).resolve().parents[1]/'data'
    catalogue = Catalogue(data/'fermat-exceptional-characters.csv')
    coeff,rows,summary = lower_rank_coefficients(catalogue,data)
    coeff.update(rank_two_coefficients(catalogue))
    if args.check_polygons:
        check_counts(coeff)
    with (args.output_dir/'asymmetric-separation-coefficients.csv').open('w',newline='') as f:
        writer = csv.writer(f,lineterminator='\n')
        writer.writerow(['smaller_size','larger_size','denominator','linear_coefficient'])
        writer.writerows([r,s,d,str(v)] for (r,s,d),v in sorted(coeff.items()))
    with (args.output_dir/'asymmetric-separation-maximal-types.csv').open('w',newline='') as f:
        writer = csv.writer(f,lineterminator='\n')
        writer.writerow(['smaller_size','larger_size','denominator','colour_A','colour_B',
                         'galois_orbit','stabilizer_order'])
        writer.writerows(rows)
    with (args.output_dir/'asymmetric-separation-type-counts.csv').open('w',newline='') as f:
        writer = csv.writer(f,lineterminator='\n')
        writer.writerow(['smaller_size','larger_size','rotation_types','galois_orbits'])
        writer.writerows([r,s,*counts] for r,groups in summary.items() for s,counts in groups.items())


if __name__=='__main__':
    main()
