#!/usr/bin/env python3
"""Exact phase obstruction for a four-term relation fixed by an order-three subgroup."""
import argparse
import csv
from itertools import combinations, permutations
from pathlib import Path


def polynomial_product(a,b,p):
    out=[0]*p
    for i,u in enumerate(a):
        if u:
            for j,v in enumerate(b):
                if v:
                    out[(i+j)%p]+=u*v
    return out


def conjugate(a):
    return a[:1]+a[:0:-1]


def vanishes(a):
    # For a prime-order root of unity the only relation among all powers
    # with rational coefficients is the sum of all p powers.
    return len(set(a))==1


def cofactor(support,subgroup,p):
    rows=list(subgroup)
    result=[]
    for omitted in range(4):
        columns=[e for i,e in enumerate(support) if i!=omitted]
        polynomial=[0]*p
        for perm in permutations(range(3)):
            sign=(-1)**sum(perm[i]>perm[j] for i,j in combinations(range(3),2))
            exponent=sum(rows[i]*columns[perm[i]] for i in range(3))%p
            polynomial[exponent]+=sign*(-1)**omitted
        assert not vanishes(polynomial)
        result.append(polynomial)
    return result


def possible_phase(support,p):
    subgroup=[a for a in range(1,p) if pow(a,3,p)==1]
    assert len(subgroup)==3
    a,*others=cofactor(support,subgroup,p)
    for b in others:
        u=polynomial_product(b,conjugate(a),p)
        v=polynomial_product(conjugate(b),a,p)
        if not (vanishes([x-y for x,y in zip(u,v)]) or
                vanishes([x+y for x,y in zip(u,v)])):
            return False
    return True


def support_orbits(p):
    # Every affine orbit has a representative containing 0 and 1.
    remaining=set((0,1,a,b) for a,b in combinations(range(2,p),2))
    while remaining:
        support=min(remaining)
        copies=set()
        all_copies=set()
        for i,j in combinations(support,2):
            for a,b in ((i,j),(j,i)):
                u=pow(b-a,-1,p)
                copies.add(tuple(sorted(u*(c-a)%p for c in support)))
        for u in range(1,p):
            for v in range(p):
                all_copies.add(tuple(sorted((u*c+v)%p for c in support)))
        assert copies<=remaining
        remaining.difference_update(copies)
        yield support,len(all_copies)


def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--output",type=Path,required=True)
    parser.add_argument("primes",nargs="*",type=int,default=[7,13,19,31,37,43])
    args=parser.parse_args()
    rows=[]
    for p in args.primes:
        local=[]
        for support,size in support_orbits(p):
            possible=possible_phase(support,p)
            local.append([p,";".join(map(str,support)),size,int(possible)])
        assert sum(r[2] for r in local)==p*(p-1)*(p-2)*(p-3)//24
        rows.extend(local)
        print(p,len(local),"support orbits, phase-admissible",sum(r[3] for r in local))
    with args.output.open("w",newline="") as f:
        writer=csv.writer(f,lineterminator="\n")
        writer.writerow(["prime","support","affine_orbit_size","phase_admissible"])
        writer.writerows(rows)


if __name__=="__main__":
    main()
