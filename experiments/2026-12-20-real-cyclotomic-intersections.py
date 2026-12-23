#!/usr/bin/env python3
"""Exact intersections over cyclotomic real subfields via Galois invariance.

For a chord pair (0,b),(c,d), the affine parameter is
 (zeta^c-1)(zeta^d-1)/((zeta^b-1)(zeta^(c+d-b)-1)).
All field membership tests use integer cyclotomic arithmetic.
"""
import argparse
import csv
import importlib.util
import sys
from collections import Counter, defaultdict
from fractions import Fraction as F
from functools import lru_cache
from itertools import combinations
from math import gcd, lcm
from pathlib import Path

ROOT=Path(__file__).resolve().parents[1]
sys.path.insert(0,str(ROOT))
from cla.formula import I_PR, X_closed, x_k

source=Path(__file__).with_name("2026-12-20-cyclotomic-parameter-counts.py")
spec=importlib.util.spec_from_file_location("cyclotomic_parameter_base",source)
base=importlib.util.module_from_spec(spec)
sys.modules[spec.name]=base
spec.loader.exec_module(base)


def generators(units, n):
    subgroup={1}
    result=[]
    for u in sorted(units):
        if u in subgroup:
            continue
        result.append(u)
        previous=set(subgroup)
        v=u
        while v not in previous:
            subgroup.update(v*w%n for w in previous)
            v=v*u%n
    assert subgroup==set(units)
    return result


def automorphisms(n,conductor,subgroup_size=None,quadratic=False):
    e=gcd(n,lcm(2,conductor))
    units=[u for u in range(1,n) if gcd(u,n)==1]
    if quadratic:
        stabilizer=([u for u in units if base.sp.kronecker_symbol(conductor,u)==1]
                    if n%conductor==0 else units)
    elif subgroup_size is None:
        # Real parameters are already fixed by complex conjugation.
        stabilizer=[u for u in units if u%e in {1%e,(-1)%e}]
    elif conductor in (e, e//2):
        p=conductor
        stabilizer=[u for u in units if pow(u,subgroup_size,p)==1]
    else:
        stabilizer=units
    return [u for u in generators(stabilizer,n) if u not in (1,n-1)]


def product_terms(a,b,ua=1,ub=1):
    return [(ua*i+ub*j,s*t) for i,s in a for j,t in b]


def difference_product(a,b):
    return [(a+b,1),(a,-1),(b,-1),(0,1)]


class Arithmetic(base.Cyclotomic):
    def zero_terms(self,terms):
        coeffs=Counter()
        for exponent,coefficient in terms:
            coeffs[exponent%self.n]+=coefficient
        compact=[(e,c) for e,c in coeffs.items() if c]
        return not compact or not any(self.evaluate(compact))

    def fixed(self,a,b,c,d,automorphisms):
        num=difference_product(c-a,d-a)
        den=difference_product(b-a,c+d-a-b)
        for u in automorphisms:
            lhs=product_terms(num,den,ua=u)
            rhs=product_terms(num,den,ub=u)
            if not self.zero_terms(lhs+[(e,-s) for e,s in rhs]):
                return False
        return True

    @lru_cache(maxsize=None)
    def inverse_num(self,k):
        order=self.n//gcd(self.n,k)
        assert order>1
        return self.evaluate([(j*k,j) for j in range(1,order)]),order

    @lru_cache(maxsize=None)
    def inverse_product(self,b,gap):
        u,du=self.inverse_num(b)
        v,dv=self.inverse_num(gap)
        num=self.evaluate([(i+j,x*y) for i,x in enumerate(u) if x
                                           for j,y in enumerate(v) if y])
        return num,du*dv

    def parameter_key(self,b,c,d):
        gap=(c+d-b)%self.n
        inv,den=self.inverse_product(b,gap)
        num=self.evaluate([(i+e,x*s) for i,x in enumerate(inv) if x
                                       for e,s in difference_product(c,d)])
        return tuple(F(x,den) for x in num)


def exact_counts(n,conductor,subgroup_size=None,quadratic=False,automorphism_list=None):
    field=Arithmetic(n)
    autom=(automorphisms(n,conductor,subgroup_size,quadratic)
           if automorphism_list is None else automorphism_list)
    anchored=Counter()
    primitive=Counter()
    for b in range(1,n):
        points=defaultdict(lambda:[0,None,n])
        other=[i for i in range(1,n) if i!=b]
        for c,d in combinations(other,2):
            if (c+d-b)%n==0:
                continue
            if not field.fixed(0,b,c,d,autom) or not field.fixed(c,d,0,b,autom):
                continue
            t=field.parameter_key(b,c,d)
            entry=points[t]
            inside=(c<b) != (d<b)
            if entry[0]:
                assert entry[1]==inside
            entry[0]+=1
            entry[1]=inside
            entry[2]=gcd(entry[2],b,c,d)
        for t,(m,inside,divisor) in points.items():
            k=m+1
            anchored[inside,k]+=1
            center=(2*b==n and t[0]==F(1,2) and not any(t[1:]))
            primitive[inside,k,0 if center else n//divisor]+=1
    def convert(counter):
        result=Counter()
        for key,value in counter.items():
            num=n*value
            assert num%(2*key[1])==0
            result[key]=num//(2*key[1])
        return result
    # Drop per-instance cached field arithmetic before the next polygon.
    field.inverse_num.cache_clear()
    field.inverse_product.cache_clear()
    return convert(anchored),convert(primitive)


def ordinary_noncentral(n):
    if n<3:
        return 0,0
    return I_PR(n)-(n%2==0),X_closed(n)


def expected(n,conductor,subgroup_size=None):
    if subgroup_size is not None and subgroup_size>=4:
        return Counter({True:(n%2==0)+2*n*(n%6==0),False:3*n*(n%6==0)})
    m=lcm(2,conductor)
    e=gcd(n,m)
    i,x=ordinary_noncentral(e)
    if n%6==0 and m%3:
        horizontal=e//2-1-(e%4==0)
        assert e%2==0 and horizontal>=0
        i_extra=n*(2+horizontal)
        x_extra=n*(3+horizontal)
    else:
        i_extra=x_extra=0
    return Counter({True:(n%2==0)+n//e*i+i_extra,False:n//e*x+x_extra})


def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--output",type=Path,required=True)
    parser.add_argument("--primitive-output",type=Path,required=True)
    parser.add_argument("--extended",action="store_true")
    args=parser.parse_args()
    cases=[(5,None,n) for n in (10,30)]
    cases += [(7,None,n) for n in (7,14,21,42)]
    cases += [(8,None,n) for n in (8,12,24)]
    cases += [(12,None,n) for n in (12,24,36)]
    cases += [(13,h,n) for h in (4,6) for n in (26,78)]
    if args.extended:
        cases += [(13,None,n) for n in (26,39,78)]
        cases += [(16,None,n) for n in (16,48)]
        cases += [(20,None,n) for n in (20,60)]
        cases += [(9,None,n) for n in (18,36)]
    rows=[]
    primitive_rows=[]
    for conductor,subgroup_size,n in cases:
        counts,primitive=exact_counts(n,conductor,subgroup_size)
        totals=Counter()
        for (inside,k),points in counts.items():
            totals[inside]+=points
            rows.append([conductor,subgroup_size or "maximal_real",n,int(inside),k,points])
        assert totals==expected(n,conductor,subgroup_size),(conductor,subgroup_size,n,totals,
                                                          expected(n,conductor,subgroup_size))
        for (inside,k,divisor),points in primitive.items():
            primitive_rows.append([conductor,subgroup_size or "maximal_real",n,int(inside),k,divisor,points])
        print(conductor,subgroup_size,n,totals,counts,flush=True)
    header=["conductor","subgroup_order","polygon","inside","multiplicity"]
    with args.output.open("w",newline="") as stream:
        writer=csv.writer(stream,lineterminator="\n")
        writer.writerow(header+["points"])
        writer.writerows(sorted(rows,key=lambda r:(r[0],str(r[1]),r[2],r[3],r[4])))
    with args.primitive_output.open("w",newline="") as stream:
        writer=csv.writer(stream,lineterminator="\n")
        writer.writerow(header+["minimal_polygon_0_for_center","points"])
        writer.writerows(sorted(primitive_rows,key=lambda r:(r[0],str(r[1]),r[2],r[3],r[4],r[5])))


if __name__=="__main__":
    main()
