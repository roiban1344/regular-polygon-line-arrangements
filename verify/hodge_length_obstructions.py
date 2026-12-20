#!/usr/bin/env python3
"""Exact parity certificates for short Hodge-character length obstructions."""

from itertools import combinations_with_replacement
from math import gcd, isqrt


def primes(n):
    return [p for p in range(2,n+1) if n%p==0 and all(p%q for q in range(2,isqrt(p)+1))]


def certify(d, character, support):
    us=[u for u in range(1,(d+1)//2) if gcd(u,d)==1]
    base=8*d  # differences of two at-most-three-term sums have digits <= 6d
    residues=[0]+[a for a in range(1,d) if 2*a!=d]
    enc={0:0}
    for a in residues[1:]:
        enc[a]=sum((2*(u*a%d)-d)*base**i for i,u in enumerate(us))
    parity=lambda a:int(min(a,d-a) in support)
    assert sum(enc[a] for a in character)==0
    assert sum(parity(a) for a in character)%2==1
    # Check against all prime distribution relations, a superset of the
    # standard generators, and against opposite pairs and the half residue.
    for p in primes(d):
        for a in range(1,d//p):
            c=[(a+j*(d//p))%d for j in range(p)]+[(-p*a)%d]
            assert all(c) and sum(parity(x) for x in c)%2==0
    assert all(parity(a)==parity(d-a) for a in range(1,d))
    if d%2==0:
        assert parity(d//2)==0
    # Any Hodge tuple of length <=6 splits into two at-most-three-term lists
    # of equal packed profile after negating the second. Zero pads the lists.
    # Equal keys are equivalent to equality in every conjugate, as no carry
    # can give a spurious equality in this base.
    seen={}
    for a,b,c in combinations_with_replacement(residues,3):
        key=enc[a]+enc[b]+enc[c]
        val=(parity(a)+parity(b)+parity(c))%2
        old=seen.setdefault(key,val)
        assert old==val
    print(f'degree {d}: parity support {support}, {len(seen)} distinct short profiles; '
          f'length seven is minimal modulo distributions')


def main():
    # These are the length-seven representatives in Miranda et al.,
    # arXiv:2609.27301v2, Tables 2 and 4.
    certify(44,(8,11,15,19,27,31,43),(11,))
    certify(132,(3,37,39,75,84,99,125),(21,23,29,37,43,45))
    certify(102,(7,19,25,60,68,87,91),(34,))
    certify(156,(24,51,63,75,87,97,149),(25,27,35,43,51,53))
    # Degree-12 Hodge tuple and its obstruction; the paper proves stability
    # under all prime lifts congruent to one modulo 12 by a retraction.
    c=(1,8,9)
    assert all(sum(u*a%12 for a in c)==18 for u in (1,5,7,11))
    for ell in (1,13,37,61,73):
        d=12*ell
        assert sum(a in (3*ell,9*ell) for a in (ell,8*ell,9*ell))%2==1
        for p in primes(d):
            for a in range(1,d//p):
                rel=[(a+j*d//p)%d for j in range(p)]+[(-p*a)%d]
                assert sum(x in (3*ell,9*ell) for x in rel)%2==0
    print('Degree-twelve obstruction and sample prime lifts verified')


if __name__=='__main__':
    main()
