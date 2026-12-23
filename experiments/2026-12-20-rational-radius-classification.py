#!/usr/bin/env python3
"""Complete rational squared-radius classification via the total-interior/exterior theorems.

1. Bound the possible primitive denominators using the Laurent polynomials of
   the three exterior families and the finite sporadic data.
2. Run the independent C++ radius test for these denominators.
3. Group the resulting pairs by an anchored chord and exact affine parameter;
   derive all-n multiplicity coefficients by Möbius inversion.

Build the C++ file as ./four-fields, then pass --enumerator ./four-fields
for step 2. Without the option, verify the stored primitive pair catalogue.
"""
import argparse
import csv
import importlib.util
import subprocess
import sys
from collections import Counter, defaultdict
from fractions import Fraction as F
from itertools import combinations, permutations
from math import gcd, lcm
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
SOURCE = Path(__file__).with_name('2026-12-20-real-cyclotomic-intersections.py')
SPEC = importlib.util.spec_from_file_location('radius_arithmetic', SOURCE)
REAL = importlib.util.module_from_spec(SPEC)
sys.modules[SPEC.name] = REAL
SPEC.loader.exec_module(REAL)

FAMILIES = (
    (2, ((2,0),(-1,0),(-1,1),(0,1))),
    (3, ((-3,0),(1,0),(1,1),(1,2))),
    (4, ((4,0),(-2,0),(-1,1),(-1,3))),
)
POWERS = {2: ((1,),(-1,)), 3: ((1,0),(0,1),(-1,-1)), 4: ((1,0),(0,1),(-1,0),(0,-1))}


def family_bound(order, family):
    powers = POWERS[order]
    degree = len(powers[0])
    zero = (0,)*degree

    def add(x,y):
        return x[0]+y[0], (x[1]+y[1]) % order

    def neg(x):
        return -x[0], -x[1] % order

    def polynomial(terms):
        values = defaultdict(lambda: [0]*degree)
        for (k,r), coefficient in terms:
            for j, value in enumerate(powers[r % order]):
                values[k][j] += coefficient*value
        return {k:tuple(v) for k,v in values.items() if any(v)}

    width_set=set()
    for b0,b1,b2,b3 in set(permutations(family)):
        b,c,d = add(b0,b1),b0,neg(b3)
        gap = add(add(c,d),neg(b))
        terms = [((0,0),1),(b,1),(c,-1),(d,-1)]
        numerator = polynomial([(add(x,neg(y)),a*b) for x,a in terms for y,b in terms])
        denominator = polynomial([((0,0),2),(gap,-1),(neg(gap),-1)])
        if not denominator:
            continue  # Identically parallel, so no finite point.
        shift,j = next((shift,j) for shift,v in denominator.items() for j,z in enumerate(v) if z)
        ratio = F(numerator.get(shift,zero)[j],denominator[shift][j])
        support = numerator.keys() | denominator.keys()
        assert not all(all(x == ratio*y for x,y in zip(numerator.get(k,zero),denominator.get(k,zero)))
                       for k in support)  # No constant rational radius family.
        width_set.add(max(support)-min(support))
    assert len(width_set)==1
    return degree*width_set.pop()


def phi(n):
    return sum(gcd(n,k)==1 for k in range(1,n+1))


def divisors(n):
    return [d for d in range(1,n+1) if n % d == 0]


def possible_denominators():
    # Non-kite total interior pairs have primitive denominator dividing 24 or 60.
    # Rational squared radii of kites force ord(exp(2i*theta)) in {1,2,3,4,6}.
    candidates = set(divisors(24)) | set(divisors(60))
    bounds = []
    for order,family in FAMILIES:
        bound = family_bound(order,family)
        bounds.append(bound)
        # phi(h) >= sqrt(h/2), so no denominator greater than 2*bound**2 qualifies.
        for h in range(1,2*bound**2+1):
            if phi(h)<=bound:
                candidates.update(divisors(lcm(order,h)))
    assert bounds==[4,12,16]
    with (ROOT/'data/fermat-exceptional-characters.csv').open() as f:
        candidates.update(int(r['denominator']) for r in csv.DictReader(f))
    return sorted(d for d in candidates if d>=4)


def read_pairs():
    with (ROOT/'data/rational-radius-primitive-pairs.csv').open() as f:
        return [(int(r['denominator']),int(r['b']),int(r['c']),int(r['d']),
                 F(int(r['radius_numerator']),int(r['radius_denominator']))) for r in csv.DictReader(f)]


def distribution(n,pairs):
    if n<3:
        return Counter()
    anchored = {}
    for d,b,c,e,q in pairs:
        if n%d:
            continue
        scale = n//d
        chords = ((0,b*scale),(c*scale,e*scale))
        for (v,w),(x,y) in (chords,chords[::-1]):
            for a,h in ((v,w),(w,v)):
                chord = ((h-a)%n,*sorted(((x-a)%n,(y-a)%n)))
                assert anchored.setdefault(chord,q)==q
    if not anchored:
        return Counter()
    arithmetic = REAL.Arithmetic(n)
    points = defaultdict(set)
    point_q = {}
    for (b,c,d),q in anchored.items():
        point = (b,arithmetic.parameter_key(b,c,d))
        points[point].add((c,d))
        assert point_q.setdefault(point,q)==q
    counts = Counter((point_q[point],len(other)+1) for point,other in points.items())
    answer = Counter()
    for (q,k),value in counts.items():
        assert n*value%(2*k)==0
        answer[q,k] = n*value//(2*k)
    arithmetic.inverse_num.cache_clear()
    arithmetic.inverse_product.cache_clear()
    return answer


def main():
    parser=argparse.ArgumentParser()
    parser.add_argument('--enumerator',type=Path)
    args=parser.parse_args()
    candidates=possible_denominators()
    print('Candidate denominators:',candidates)
    if args.enumerator:
        with (ROOT/'data/rational-radius-primitive-pairs.csv').open('w') as f:
            subprocess.run([str(args.enumerator),'rational-radius',*map(str,candidates)],stdout=f,check=True)
    pairs=read_pairs()
    assert all(d in candidates and gcd(d,b,c,e)==1 for d,b,c,e,q in pairs)
    assert len(pairs)==79
    Q=sorted({q for d,b,c,e,q in pairs})
    assert len(Q)==13
    print('Primitive pairs:',len(pairs),'rational radii squared:',[str(q) for q in Q])
    D=lcm(*(d for d,b,c,e,q in pairs))
    coefficients={}
    output=[]
    for n in divisors(D):
        if n<3:
            continue
        counts=distribution(n,pairs)
        for q in Q:
            for k in range(2,8):
                assert counts[q,k]%n==0
                coefficient=counts[q,k]//n-sum(coefficients.get((d,q,k),0) for d in divisors(n) if d<n)
                coefficients[n,q,k]=coefficient
                if coefficient:
                    output.append((q.numerator,q.denominator,k,n,coefficient))
    output.sort(key=lambda row:(F(row[0],row[1]),row[2],row[3]))
    with (ROOT/'data/rational-radius-coefficients.csv').open('w',newline='') as f:
        out=csv.writer(f,lineterminator='\n')
        out.writerow(('radius_numerator','radius_denominator','multiplicity','divisor','coefficient_n_delta_d'))
        out.writerows(output)
    print('Universal denominator:',D,'nonzero coefficients:',len(output))


if __name__=='__main__':
    main()
