#!/usr/bin/env python3
"""Exact anchored incidence enumeration of equal-length crystallographic roots.

Coordinates are twice the usual roots, so all projections and coplanarity
tests use integers. A nonvertex point lies on at most one chord through any
given root. Root transitivity therefore converts anchored counts to the
full configuration without enumerating the Weyl group.
"""
import argparse
import csv
from collections import Counter, defaultdict
from fractions import Fraction as F
from itertools import combinations, product
from math import gcd, comb
from pathlib import Path


def dot(a,b):
    return sum(x*y for x,y in zip(a,b))


def sub(a,b):
    return tuple(x-y for x,y in zip(a,b))


def a_roots(rank):
    return [tuple(2 if k==i else -2 if k==j else 0 for k in range(rank+1))
            for i in range(rank+1) for j in range(rank+1) if i!=j]


def d_roots(rank):
    return [tuple(2*s if k==i else 2*t if k==j else 0 for k in range(rank))
            for i,j in combinations(range(rank),2) for s,t in product((-1,1),repeat=2)]


def e_roots(rank):
    e8=d_roots(8)+[v for v in product((-1,1),repeat=8) if sum(x<0 for x in v)%2==0]
    if rank<=7:
        e8=[r for r in e8 if r[6]+r[7]==0]
    if rank<=6:
        e8=[r for r in e8 if r[5]+r[7]==0]
    assert len(e8)=={6:72,7:126,8:240}[rank]
    return e8


def projection_groups(vertices,a,b):
    v=sub(b,a)
    norm=dot(v,v)
    groups=defaultdict(list)
    for c in vertices:
        if c==a or c==b:
            continue
        diff=sub(c,a)
        vd=dot(v,diff)
        projected=tuple(norm*x-vd*y for x,y in zip(diff,v))
        divisor=gcd(*projected)
        assert divisor
        if next(x for x in projected if x)<0:
            divisor=-divisor
        groups[tuple(x//divisor for x in projected)].append(c)
    return groups.values()


def anchored_points(vertices):
    a=vertices[0]
    radius=dot(a,a)
    assert radius==8 and all(dot(b,b)==radius for b in vertices)
    anchored=Counter()
    unique=set()
    for b in vertices[1:]:
        v=sub(b,a)
        vv=dot(v,v)
        parameters=defaultdict(Counter)
        for group in projection_groups(vertices,a,b):
            for c,d in combinations(group,2):
                w=sub(d,c)
                ww=dot(w,w)
                vw=dot(v,w)
                determinant=vv*ww-vw*vw
                if not determinant:
                    continue
                delta=sub(c,a)
                vd,wd=dot(v,delta),dot(w,delta)
                t=F(ww*vd-vw*wd,determinant)
                s=F(vw*vd-vv*wd,determinant)
                assert tuple(x+t*y for x,y in zip(a,v))==tuple(x+s*y for x,y in zip(c,w))
                assert t not in (0,1) and s not in (0,1)
                parameters[t][dot(c,d)]+=1
        for t,pairs in parameters.items():
            p=tuple(x+t*y for x,y in zip(a,v))
            assert p not in unique
            unique.add(p)
            # Actual root length squared is 2, not 8.
            q=dot(p,p)/4
            k=1+sum(pairs.values())
            edge_count=(dot(a,b)==4)+pairs[4]
            anchored[q,k,k-edge_count]+=1
    return anchored


def predicted(family,rank):
    if family=="A":
        n=rank*(rank+1)
        h=rank+1
        m1={2:6*comb(rank+1,4)} if rank>=3 else {}
    elif family=="D":
        n=2*rank*(rank-1)
        h=2*rank-2
        m1=Counter()
        m1[rank-1]+=2*rank
        if rank>=4:
            m1[3]+=16*comb(rank,4)
    else:
        n={6:72,7:126,8:240}[rank]
        h={6:12,7:18,8:30}[rank]
        m={6:4,7:5,8:7}[rank]
        m1={m:n*(n-2-4*(h-2))//(2*m)}
    result=Counter({
        (F(0), n//2, n//2):1,
        (F(1,2), h-1, h-1):n,
        (F(2,3), 2, 2):n*(h-2),
        (F(6), 2, 0):n*(h-2),
        (F(14), 2, 1):2*n*(h-2),
    })
    for m,count in m1.items():
        result[F(1),m,m]+=count
    return result


def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--output",type=Path,required=True)
    parser.add_argument("--max-classical",type=int,default=8)
    args=parser.parse_args()
    rows=[]
    families=[("A",r,a_roots(r)) for r in range(2,args.max_classical+1)]
    families += [("D",r,d_roots(r)) for r in range(3,args.max_classical+1)]
    families += [("E",r,e_roots(r)) for r in (6,7,8)]
    for family,rank,vertices in families:
        anchored=anchored_points(vertices)
        actual=Counter()
        print(f"{family}{rank}: {sum(anchored.values())} anchored intersection points",flush=True)
        for (q,k,diagonals),a in sorted(anchored.items()):
            n=len(vertices)*a
            assert n%(2*k)==0
            points=n//(2*k)
            actual[q,k,diagonals]=points
            location="boundary" if q==1 else "interior" if q<1 else "outside"
            rows.append([family,rank,len(vertices),str(q),k,diagonals,a,points,location])
        assert actual==predicted(family,rank),(family,rank,actual,predicted(family,rank))
    with args.output.open("w",newline="") as stream:
        writer=csv.writer(stream,lineterminator="\n")
        writer.writerow(["family","rank","roots","squared_norm","line_multiplicity","diagonal_multiplicity",
                         "anchored_points","points","location"])
        writer.writerows(rows)


if __name__=="__main__":
    main()
