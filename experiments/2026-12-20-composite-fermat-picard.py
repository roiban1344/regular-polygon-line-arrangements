"""Exact Picard counts from the additive energy of the four-arc signature graph.

Checks the no-jump classification for every degree 4..150 and Frobenius
subgroup, and the closed formulas for fixed-point-free odd-order Frobenius
subgroups and twice-prime degrees. No finite-field enumeration is needed.
"""

import csv
from collections import Counter
from math import gcd
from pathlib import Path
import runpy

import sympy as sp


ROOT = Path(__file__).resolve().parents[1]
ARC = runpy.run_path(str(ROOT/'experiments'/'2026-12-20-fermat-newton-chords.py'))


def signature_graph_energy(n, group, cosets):
    """Encode the integer profiles without carry ambiguity, then count pair sums."""
    if n-1 in group:
        return n**3 - 4*n*n + 6*n - 2
    representatives = [c for c in cosets if min(c) < min(-u % n for u in c)]
    bits = (4*n*len(group)).bit_length()
    keys = [0] * n
    for b in range(1, n):
        for coset in representatives:
            coordinate = sum(2*(b*u % n)-n for u in coset)
            keys[b] = (keys[b] << bits) + coordinate
    sums = Counter()
    for a in range(1, n):
        sums[2*a % n, 2*keys[a]] += 1
        for b in range(a+1, n):
            sums[(a+b) % n, keys[a]+keys[b]] += 2
    return 1 + sum(count*count for count in sums.values())


def energy_over_order(m, h):
    sums = Counter((a+b) % m for a in h for b in h)
    energy, rem = divmod(sum(v*v for v in sums.values()), len(h))
    assert rem == 0
    return energy


def semiregular_formula(n, group):
    f = len(group)
    intersection = 0
    for d in sp.divisors(n):
        if d > 1:
            h = {u % d for u in group}
            assert len(h) == f
            intersection += int(sp.totient(d))*energy_over_order(d, h)
    result = 1 + 3*((n-1)*(n-1+(f-1)**2)-intersection)
    if f <= 15:
        # Collect all nontrivial relations simultaneously using gcds.
        corrections = 0
        for a in group:
            for b in group:
                for c in group:
                    if sorted((1,a)) != sorted((b,c)):
                        corrections += gcd(n,1+a-b-c)-1
        assert result == 1+3*(n-1)*(n-2+(f-1)*(f-3))-3*corrections
    return result


def twice_prime_formula(l, group):
    h = {u % l for u in group}
    f = len(h)
    if f % 2 == 0:
        return (2*l)**3-4*(2*l)**2+12*l-2
    t = energy_over_order(l,h)
    even = 3*(l-1)*(l-1+(f-1)**2-t)
    k, x = 1, 2 % l
    while x not in h:
        k += 1
        x = 2*x % l
    if k == 1:
        mixed = l*(l-1)*f
        odd = l**3
    else:
        paired = (l-1)*(l-1+(f-1)**2)
        one_edge = sum((2*a-1)%l in h for a in h)
        mixed = (l-1)+paired+(2 if k==2 else 4)*(l-1)*one_edge
        if k > 2:
            two_edges = sum((4*a-2*b-1)%l in h for a in h for b in h)
            mixed += (2 if k==4 else 4)*(l-1)*two_edges
        odd = even+6*(l-1)+1
        if k == 3:
            triangle = sum((1+2*a+4*b)%l == 0 for a in h for b in h)
            odd += 8*(l-1)*triangle
    return 1+even+6*mixed+odd


def new_index(n, group):
    """An explicit extra pure index for a nontrivial stabilizer of a residue."""
    for r in group:
        if r == 1 or gcd(r-1,n) == 1:
            continue
        e = n//gcd(r-1,n)
        a = next(a for a in range(n-e+1,n) if r*a % n < n-e)
        c = (a+e) % n
        index = a, -r*a % n, -c % n, r*c % n
        assert all(index) and sum(index) % n == 0
        assert ARC['winding'](index,1,n) == 1
        return index
    return None


def rows(limit):
    for n in range(4,limit+1):
        groups = list(ARC['subgroups'](n))
        base = signature_graph_energy(n, groups[0][0], groups[0][2])
        assert groups[0][0] == (1,)
        for group,generators,cosets in groups:
            pure = signature_graph_energy(n,group,cosets)
            f = len(group)
            free = all(gcd(u-1,n) == 1 for u in group if u != 1)
            assert (pure==base) == (f==1 or (f==3 and free)), (n,group,base,pure)
            witness = new_index(n,group)
            if witness is not None:
                assert pure > base
                assert all(sum(ARC['winding'](witness,u,n) for u in c)==0 for c in cosets)
            if f > 1 and f % 2 and free:
                assert pure == semiregular_formula(n,group), (n,group,pure)
            if n%2==0 and sp.isprime(n//2) and n//2>=3:
                assert pure == twice_prime_formula(n//2,group), (n,group,pure)
            yield n,';'.join(map(str,generators)),f,int(free),base,pure,pure-base, \
                '' if witness is None else ' '.join(map(str,witness))


if __name__=='__main__':
    output = ROOT/'data'/'fermat-composite-picard.csv'
    with output.open('w',newline='') as file:
        writer=csv.writer(file)
        writer.writerow(('degree','p_residues','frobenius_order','fixed_point_free','picard_complex',
                         'picard_reduction','jump','explicit_new_index'))
        data=list(rows(150))
        writer.writerows(data)
    print('Checked degree/subgroup cases:',len(data))
    print('Unchanged nontrivial cases:',sum(row[2]>1 and row[6]==0 for row in data))
