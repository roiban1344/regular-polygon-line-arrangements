#!/usr/bin/env python3
"""Compute minimal integral scalings and rotation classes of rational-radius points."""
import csv
import importlib.util
import sys
from collections import defaultdict
from math import gcd, lcm
from pathlib import Path

import sympy as sp

ROOT=Path(__file__).resolve().parents[1]
source=Path(__file__).with_name('2026-12-20-rational-radius-classification.py')
spec=importlib.util.spec_from_file_location('rational_radius',source)
rad=importlib.util.module_from_spec(spec)
sys.modules[spec.name]=rad
spec.loader.exec_module(rad)


def coordinate(arithmetic,b,c,d):
    t=arithmetic.parameter_key(b,c,d)
    coefficients=arithmetic.evaluate([(i+b,x) for i,x in enumerate(t) if x]+[(i,-x) for i,x in enumerate(t) if x]+[(0,1)])
    denominator=lcm(*(x.denominator for x in coefficients))
    return denominator,tuple(int(denominator*x) for x in coefficients)


def rotations_in(arithmetic,terms):
    """Rotate an integer coordinate expressed as signed powers of a root."""
    for a in range(arithmetic.n):
        yield arithmetic.evaluate([(i+a,c) for i,c in terms])


def conjugate_degree(arithmetic,terms):
    return len({arithmetic.evaluate([(u*i,c) for i,c in terms])
                for u in range(arithmetic.n) if gcd(u,arithmetic.n)==1})


def polynomial(d,coefficients):
    x,z=sp.symbols('x z')
    expression=sum(c*z**i for i,c in enumerate(coefficients) if c)
    p=sp.Poly(sp.resultant(sp.cyclotomic_poly(d,z),x-expression,z),x).sqf_part().monic()
    return str(p.as_expr())


def main():
    pairs=rad.read_pairs()
    D=lcm(*(d for d,b,c,e,q in pairs))
    master=rad.REAL.Arithmetic(D)
    fields={d:rad.REAL.Arithmetic(d) for d,b,c,e,q in pairs}
    classes=defaultdict(list)
    for d,b,c,e,q in pairs:
        arithmetic=fields[d]
        denominator,coefficients=coordinate(arithmetic,b,c,e)
        terms=[(i,c) for i,c in enumerate(coefficients) if c]
        embedded=[(i*(D//d),c) for i,c in terms]
        key=min(rotations_in(master,embedded))
        classes[q,denominator,key].append((d,terms))
    output=[]
    for (q,den,key),seeds in classes.items():
        # Select a small-degree representative among rotations in the primitive seed polygons.
        best=None
        for d,terms in seeds:
            arithmetic=fields[d]
            for vector in rotations_in(arithmetic,terms):
                sparse=[(i,c) for i,c in enumerate(vector) if c]
                degree=conjugate_degree(arithmetic,sparse)
                score=(degree,d,sum(abs(c) for c in vector),vector)
                if best is None or score<best:
                    best=score
        degree,d,weight,vector=best
        norm=den*den*q
        assert norm.denominator==1
        output.append((q,den,int(norm),d,degree,polynomial(d,vector)))
    # Keep one row for each geometric rotation class, even when polynomials coincide.
    output.sort()
    with (ROOT/'data/rational-radius-coordinate-classes.csv').open('w',newline='') as f:
        out=csv.writer(f,lineterminator='\n')
        out.writerow(('radius_squared','integral_multiplier','integer_norm','representative_polygon','representative_degree','minimal_polynomial_of_scaled_coordinate'))
        out.writerows((str(q),den,norm,d,degree,p) for q,den,norm,d,degree,p in output)
    print('Rotation classes in',D,'gon:',len(output))
    for row in output:
        if row[0]==2:print(row)


if __name__=='__main__':
    main()
