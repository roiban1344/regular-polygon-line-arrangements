#!/usr/bin/env python3
"""Independent exact cyclotomic-field verification of affine lift counts."""
import argparse
import csv
from collections import Counter, defaultdict
from fractions import Fraction as F
from itertools import combinations
from math import gcd
from pathlib import Path

import sympy as sp


def sign(x,y):
    # x+y*phi = a+b*sqrt(5).
    a,b=x+y/2,y/2
    if a==0:
        return (b>0)-(b<0)
    if b==0 or (a>0)==(b>0):
        return (a>0)-(a<0)
    difference=a*a-5*b*b
    return ((difference>0)-(difference<0))*((a>0)-(a<0))


class Cyclotomic:
    def __init__(self,n):
        self.n=n
        x=sp.Symbol("x")
        polynomial=sp.Poly(sp.cyclotomic_poly(n,x),x)
        degree=polynomial.degree()
        coefficients=[int(polynomial.nth(j)) for j in range(degree)]
        power=[1]+[0]*(degree-1)
        self.powers=[]
        for k in range(n):
            self.powers.append(tuple(power))
            carry=power[-1]
            power=[0]+power[:-1]
            power=[a-carry*b for a,b in zip(power,coefficients)]
        assert power==[1]+[0]*(degree-1)
        self.degree=degree

    def cross_terms(self,a,b,c,d):
        terms=[(b-d,1),(b-c,-1),(a-d,-1),(a-c,1)]
        return terms+[(-e,-s) for e,s in terms]

    def evaluate(self,terms):
        result=[0]*self.degree
        for exponent,coefficient in terms:
            power=self.powers[exponent%self.n]
            for i,value in enumerate(power):
                result[i]+=coefficient*value
        return tuple(result)

    def denominator(self,terms):
        den=self.evaluate(terms)
        if not any(den):
            return None
        first=next(i for i,d in enumerate(den) if d)
        if self.n%5!=0:
            return den,first,None,None
        # phi=1+zeta_5+zeta_5^{-1}.
        shift=self.n//5
        phi_den=self.evaluate(terms+[(e+shift,s) for e,s in terms]
                                  +[(e-shift,s) for e,s in terms])
        second=next(i for i,d in enumerate(den) if den[first]*phi_den[i]!=d*phi_den[first])
        return den,first,phi_den,second

    def parameter(self,terms,denominator):
        num=self.evaluate(terms)
        den,i,phi_den,j=denominator
        if phi_den is None:
            u=F(num[i],den[i])
            return (u,F(0)) if all(x==u*y for x,y in zip(num,den)) else None
        determinant=den[i]*phi_den[j]-phi_den[i]*den[j]
        u=F(num[i]*phi_den[j]-phi_den[i]*num[j],determinant)
        v=F(den[i]*num[j]-num[i]*den[j],determinant)
        if all(x==u*y+v*z for x,y,z in zip(num,den,phi_den)):
            return u,v
        return None


def classify(n):
    field=Cyclotomic(n)
    anchored={"Q":Counter(),"Q(sqrt(5))":Counter()}
    primitive=Counter()
    for b in range(1,n):
        counts=defaultdict(Counter)
        gcds={}
        for c,d in combinations([j for j in range(1,n) if j!=b],2):
            den=field.denominator(field.cross_terms(0,b,c,d))
            if den is None:
                continue
            t=field.parameter(field.cross_terms(0,c,c,d),den)
            if t is None:
                continue
            s=field.parameter(field.cross_terms(0,c,0,b),den)
            if s is None:
                continue
            counts[t]["Q(sqrt(5))"]+=1
            if t[1]==s[1]==0:
                counts[t]["Q"]+=1
            gcds[t]=gcd(gcds.get(t,n),b,c,d)
        for (u,v),counts_at in counts.items():
            inside=sign(u,v)>0 and sign(1-u,-v)>0
            center=(2*b==n and u==F(1,2) and v==0)
            for name,count in counts_at.items():
                anchored[name][inside,count+1]+=1
            primitive[inside,counts_at["Q(sqrt(5))"]+1,0 if center else n//gcds[u,v]]+=1
    def total(a):
        result=Counter()
        for key,count in a.items():
            k=key[1]
            assert n*count%(2*k)==0
            result[key]=n*count//(2*k)
        return result
    return {name:total(a) for name,a in anchored.items()},total(primitive)


def predicted(n,field):
    d=gcd(n,6 if field=="Q" else 30)
    base={
        1:(0,0,0,0),2:(0,0,0,0),3:(0,0,0,0),
        5:(5,5,0,0),6:(12,18,0,0),10:(140,280,20,20),
        15:(15,15,0,0),30:(600,1050,60,60),
    }
    i,x,i3,x3=base[d]
    counts=Counter()
    for key,k in [((True,2),i),((False,2),x),((True,3),i3),((False,3),x3)]:
        if k:
            counts[key]+=n//d*k
    if n%2==0 and n>=4:
        counts[True,n//2]+=1
    return counts


def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--output",type=Path,required=True)
    parser.add_argument("--primitive-output",type=Path,required=True)
    parser.add_argument("polygons",nargs="*",type=int,default=[3,5,6,7,10,12,15,20,21,30,35,42,60])
    args=parser.parse_args()
    rows=[]
    extra=[]
    for n in args.polygons:
        counts,primitive=classify(n)
        for name,c in counts.items():
            assert c==predicted(n,name),(n,name,c,predicted(n,name))
            for (inside,k),points in sorted(c.items()):
                rows.append([n,name,int(inside),k,points])
        for (inside,k,d),points in sorted(primitive.items()):
            extra.append([n,int(inside),k,d,points])
        print(n,counts,"primitive",primitive,flush=True)
    with args.output.open("w",newline="") as stream:
        writer=csv.writer(stream,lineterminator="\n")
        writer.writerow(["polygon","coefficient_field","inside","multiplicity","points"])
        writer.writerows(rows)
    with args.primitive_output.open("w",newline="") as stream:
        writer=csv.writer(stream,lineterminator="\n")
        writer.writerow(["polygon","inside","multiplicity","minimal_polygon_0_for_center","points"])
        writer.writerows(extra)


if __name__=="__main__":
    main()
