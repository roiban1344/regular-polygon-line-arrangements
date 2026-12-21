#!/usr/bin/env python3
"""Exact Galois density histogram of actual finite nonvertex polygon intersections."""

import argparse
import csv
from collections import Counter, defaultdict
from fractions import Fraction as F
from itertools import combinations
from math import comb, gcd
from pathlib import Path

from flint import fmpq_poly, fmpz_poly


def crossing(a,b,c,d,n):
    return ((c-a)%n < (b-a)%n) != ((d-a)%n < (b-a)%n)


def modular_power(x,n,modulus):
    value = fmpq_poly([1])
    while n:
        if n%2:
            value = value*x%modulus
        x = x*x%modulus
        n //= 2
    return value


def actual_histogram(n):
    modulus = fmpq_poly(fmpz_poly.cyclotomic(n))
    roots = [fmpq_poly([1])]
    X = fmpq_poly([0,1])
    for _ in range(1,n):
        roots.append(roots[-1]*X%modulus)
    inv = {}
    for t in range(1,n):
        g,a,_ = (roots[t]-1).xgcd(modulus)
        assert g==1
        inv[t] = a%modulus
    units = [u for u in range(1,n) if gcd(u,n)==1]
    # Opposite units preserve crossing; evaluate only one in each pair.
    half = [u for u in units if u<n-u]
    counters = defaultdict(Counter)
    anchored_parallel = 0
    anchored_center = 0
    pair_hist = Counter()

    for x,y,z in combinations(range(1,n),3):
        for a,b,c,d in ((0,x,y,z),(0,y,x,z),(0,z,x,y)):
            p,q = (a+b)%n,(c+d)%n
            if p==q:
                anchored_parallel += 1
                pair_hist[0] += 1
                continue
            numerator = (roots[p]*(roots[c]+roots[d])-roots[q]*(roots[a]+roots[b]))%modulus
            P = numerator*roots[(-q)%n]*inv[(p-q)%n]%modulus
            rho = 2*sum(crossing(u*a%n,u*b%n,u*c%n,u*d%n,n) for u in half)
            pair_hist[rho] += 1
            if not P:
                anchored_center += 1
                assert rho==len(units)
                continue
            # P^n identifies exactly the orbit under rotation, even at
            # sector boundaries. No numerical grouping is used.
            key = tuple(modular_power(P,n,modulus).coeffs())
            counters[key][rho] += 1

    histogram = Counter()
    # A noncentral intersection has an n-element rotation orbit. Each
    # orbit contributes 4*binom(k,2) anchored pairs, for line multiplicity k.
    multiplicity = {4*comb(k,2):k for k in range(2,8)}
    for counts in counters.values():
        assert len(counts)==1
        rho,num = next(iter(counts.items()))
        histogram[rho,multiplicity[num]] += n
    center_lines = n//2 if n%2==0 else 0
    if center_lines>=2:
        assert anchored_center==center_lines-1
        histogram[len(units),center_lines] += 1
    else:
        assert anchored_center==0

    par = F(n*anchored_parallel,4)
    assert par.denominator==1
    # Recover the unordered-pair histogram from the actual point histogram.
    recovered = Counter({0:int(par)})
    for (rho,k),num in histogram.items():
        recovered[rho] += comb(k,2)*num
    pairs = {rho:F(n*num,4) for rho,num in pair_hist.items()}
    assert all(num.denominator==1 for num in pairs.values())
    assert recovered==Counter(pairs)
    assert sum(pairs.values())==3*comb(n,4)
    print(f'n={n}: finite nonvertex points={sum(histogram.values())}, parallel pairs={par}')
    return len(units),histogram,int(par),pairs


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--degrees',nargs='+',type=int,required=True)
    parser.add_argument('--output',type=Path,required=True)
    args = parser.parse_args()
    with args.output.open('w',newline='') as f:
        writer = csv.writer(f,lineterminator='\n')
        writer.writerow(['n','unit_count','interior_conjugates','line_multiplicity','point_count'])
        for n in args.degrees:
            phi,h,_,_ = actual_histogram(n)
            for (rho,k),num in sorted(h.items()):
                writer.writerow([n,phi,rho,k,num])


if __name__=='__main__':
    main()
