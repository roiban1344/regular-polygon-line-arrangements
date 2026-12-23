#!/usr/bin/env python3
"""Find explicit genus-two curves realizing the three ordinary surface polynomials."""
import csv
import importlib.util
import itertools
import sys
from pathlib import Path

import sympy as sp

ROOT=Path(__file__).resolve().parents[1]
source=Path(__file__).with_name('2026-12-20-weil-gauss-jacobi-sums.py')
spec=importlib.util.spec_from_file_location('weil_finite_fields',source)
ff=importlib.util.module_from_spec(spec)
sys.modules[spec.name]=ff
spec.loader.exec_module(ff)
x=sp.Symbol('x')


def evaluate(F,coeff,x):
    v=0
    for c in reversed(coeff):
        v=F.add(F.multiply(v,x),c)
    return v


def odd_count(F,coeff):
    squares={F.multiply(y,y) for y in range(1,F.q)}
    result=0
    for a in range(F.q):
        y=evaluate(F,coeff,a)
        result+=1 if y==0 else 2 if y in squares else 0
    # Monic degree 5 or 6; the even-degree leading coefficient is square.
    return result+(1 if (len(coeff)-1)%2 else 2)


def odd_curve(p,target):
    fields=[ff.make_field(p,r) for r in (1,2)]
    for degree in (5,6):
        for coeff in itertools.product(range(p),repeat=degree):
            coeff=(*coeff,1)
            if odd_count(fields[0],coeff)!=target[0]:
                continue
            poly=sp.Poly(sum(c*x**i for i,c in enumerate(coeff)),x,modulus=p)
            if sp.gcd(poly,poly.diff()).degree()!=0:
                continue
            if odd_count(fields[1],coeff)==target[1]:
                return coeff
    raise AssertionError('curve not found')


def even_count(F,h,f):
    total=0
    for a in range(F.q):
        hx,fx=evaluate(F,h,a),evaluate(F,f,a)
        for y in range(F.q):
            if F.add(F.multiply(y,y),F.multiply(hx,y))==fx:
                total+=1
    # h has degree 3 with leading 1, f degree at most 5; two smooth points at infinity.
    return total+2


def even_curve(target):
    fields=[ff.make_field(2,r) for r in (1,2)]
    for h in ((1,1,0,1),(1,0,1,1)):
        hp=sp.Poly(sum(c*x**i for i,c in enumerate(h)),x,modulus=2)
        assert hp.is_irreducible
        for f in itertools.product(range(2),repeat=6):
            fp=sp.Poly(sum(c*x**i for i,c in enumerate(f)),x,modulus=2)
            if sp.gcd(hp,fp*hp.diff()**2+fp.diff()**2).degree()!=0:
                continue
            if all(even_count(F,h,f)==t for F,t in zip(fields,target)):
                return h,f
    raise AssertionError('curve not found')


if __name__=='__main__':
    rows=[]
    h,f=even_curve((6,6))
    rows.append((2,';'.join(map(str,h)),';'.join(map(str,f)),6,6,19))
    for p,a,b in [(3,-2,2),(5,4,8)]:
        target=(p+1+a,p*p+1-a*a+2*b)
        f=odd_curve(p,target)
        rows.append((p,'0',';'.join(map(str,f)),*target,1+a+b+p*a+p*p))
    with (ROOT/'data/weil-ordinary-surface-curves.csv').open('w',newline='') as f:
        out=csv.writer(f,lineterminator='\n')
        out.writerow(('prime','h_coefficients_low_to_high','f_coefficients_low_to_high','points_over_Fp','points_over_Fp2','jacobian_points_over_Fp'))
        out.writerows(rows)
    for row in rows:print(row)
