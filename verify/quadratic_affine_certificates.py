#!/usr/bin/env python3
"""Small exact certificates used in the classification over real quadratic fields."""
from collections import Counter
from fractions import Fraction as F
from itertools import combinations
from math import gcd
import importlib.util
import sys
from pathlib import Path

import sympy as sp

source=Path(__file__).with_name("real_cyclotomic_intersections.py")
spec=importlib.util.spec_from_file_location("quadratic_real",source)
real=importlib.util.module_from_spec(spec)
sys.modules[spec.name]=real
spec.loader.exec_module(real)


def seven_relations():
    powers=[sp.Matrix([int(i==j) for i in range(6)]) for j in range(6)]+[sp.Matrix([-1]*6)]
    # beta = 1+2(zeta+zeta^2+zeta^4) has beta^2=-7.
    beta=[powers[i]+2*(powers[(i+1)%7]+powers[(i+2)%7]+powers[(i+4)%7]) for i in range(7)]
    remaining=set(combinations(range(7),4))
    orbits=[]
    for support in ((0,1,2,3),(0,1,2,4)):
        orbit={tuple(sorted((u*x+v)%7 for x in support)) for u in range(1,7) for v in range(7)}
        assert orbit<=remaining
        remaining.difference_update(orbit)
        a,*others=support
        matrix=sp.Matrix.hstack(*(v for i in others for v in (powers[i],beta[i])))
        solution=matrix.inv()*(-powers[a])
        coeff=list(zip(solution[::2],solution[1::2]))
        assert any(q and r for q,r in coeff)
        orbits.append((support,len(orbit),coeff))
    assert not remaining
    print("7th-root support certificates",orbits)


def det3(rows):
    # Arithmetic in Q(sqrt(6)).
    def add(a,b):
        return (a[0]+b[0],a[1]+b[1])
    def neg(a):
        return (-a[0],-a[1])
    def mul(a,b):
        return (a[0]*b[0]+6*a[1]*b[1],a[0]*b[1]+a[1]*b[0])
    a,b,c=rows
    result=(F(0),F(0))
    for i,j,k,sign in [(0,1,2,1),(1,2,0,1),(2,0,1,1),
                         (2,1,0,-1),(1,0,2,-1),(0,2,1,-1)]:
        product=mul(mul(a[i],b[j]),c[k])
        result=add(result,product if sign==1 else neg(product))
    return result


def subtract(a,b):
    return tuple((u[0]-v[0],u[1]-v[1]) for u,v in zip(a,b))


def primitive_sqrt6():
    n=24
    field=real.Arithmetic(n)
    scalar=field.evaluate([(2+3,1),(2-3,1),(-2+3,1),(-2-3,1)])
    # 1, i, sqrt(2), i sqrt(2), interleaved with their sqrt(6) multiples.
    pieces=[[(0,1)],[(6,1)],[(3,1),(-3,1)],[(9,1),(3,1)]]
    # The last entry must be i*sqrt(2) = zeta^9+zeta^3.
    scalar_terms=[(2+3,1),(2-3,1),(-2+3,1),(-2-3,1)]
    basis=[]
    for terms in pieces:
        basis.append(sp.Matrix(field.evaluate(terms)))
        basis.append(sp.Matrix(field.evaluate(real.product_terms(terms,scalar_terms))))
    inverse=sp.Matrix.hstack(*basis).inv()
    coordinates=[]
    for z in field.powers:
        coeff=inverse*sp.Matrix(z)
        coordinates.append(tuple((F(coeff[2*i]),F(coeff[2*i+1])) for i in range(4)))
    orbits=Counter()
    for b,c,d in combinations(range(1,n),3):
        if gcd(n,b,c,d)!=1:
            continue
        support=(0,b,c,d)
        if {(x+12)%n for x in support}==set(support):
            continue  # two diameters, only the center
        differences=[subtract(coordinates[j],coordinates[0]) for j in (b,c,d)]
        rows=list(zip(*differences))
        if any(det3(triple)!=(0,0) for triple in combinations(rows,3)):
            continue
        key=min(tuple(sorted((j+u)%24 for j in support)) for u in range(24))
        orbits[key]+=1
    assert orbits==Counter({(0,1,7,8):4,(0,5,11,16):4})
    # Both nonparallel pairings in each rotation orbit have parameter 3 +/- sqrt(6).
    for a in (1,5):
        for b,c,d,sign in [(a,a+6,2*a+6,1),(a+6,a,2*a+6,-1)]:
            t=field.parameter_key(b,c,d)
            assert t==tuple(3*(i==0)+sign*x for i,x in enumerate(scalar))
    print("sqrt(6) primitive affine four-set representatives",orbits)


if __name__=="__main__":
    seven_relations()
    primitive_sqrt6()
