#!/usr/bin/env python3
"""Independent exact orbit verification of the D_n root polytope formulas."""
import argparse
import csv
import importlib.util
import sys
from collections import Counter
from itertools import combinations, product
from math import factorial
from pathlib import Path

source = Path(__file__).with_name("120_cell_intersections.py")
spec = importlib.util.spec_from_file_location("dn_spherical",source)
spherical=importlib.util.module_from_spec(spec)
sys.modules[spec.name]=spherical
spec.loader.exec_module(spherical)
coxeter=spherical.coxeter
Q, vector, dot=coxeter.Q,coxeter.vector,coxeter.dot


def dn_vertices(n):
    vertices=[]
    for i,j in combinations(range(n),2):
        for a,b in product((-1,1),repeat=2):
            vertices.append(vector(a if k==i else b if k==j else 0 for k in range(n)))
    return vertices


def bn_simples(n):
    return [vector(1 if k==i else -1 if k==i+1 else 0 for k in range(n))
            for i in range(n-1)]+[vector(1 if k==n-1 else 0 for k in range(n))]


def orbit_size(point):
    values=Counter(point)
    size=factorial(len(point))*2**(len(point)-values[Q(0)])
    for count in values.values():
        size//=factorial(count)
    return size


def expected(n):
    d={
        (Q(0),)*n: (n*(n-1),"interior"),
        (Q(1),)+(Q(0),)*(n-1): (n-1,"boundary"),
        (Q(1)/2,Q(1)/2)+(Q(0),)*(n-2): (2*n-3,"interior"),
        (Q(2)/3,Q(1)/3,Q(1)/3)+(Q(0),)*(n-3): (2,"interior"),
        (Q(2),Q(1),Q(1))+(Q(0),)*(n-3): (2,"outside"),
        (Q(3),Q(2),Q(1))+(Q(0),)*(n-3): (2,"outside"),
    }
    if n>=4:
        d[(Q(1)/2,)*4+(Q(0),)*(n-4)]=(3,"boundary")
    return d


def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--max-rank",type=int,default=8)
    parser.add_argument("--output",type=Path,required=True)
    args=parser.parse_args()
    rows=[]
    for n in range(3,args.max_rank+1):
        vertices=dn_vertices(n)
        simples=bn_simples(n)
        anchor=vector((1,1)+(0,)*(n-2))
        assert spherical.point_orbit(anchor,simples)==set(vertices)
        stabilizer=[a for a in simples if not dot(a,anchor)]
        points,pairs,_=spherical.anchored_catalogue(vertices,anchor,simples,stabilizer)
        predicted=expected(n)
        assert points==set(predicted)
        observed=Counter()
        for point,(k,location) in predicted.items():
            lines,diagonals,_=coxeter.incident_chords(point,vertices,Q(1))
            assert lines==k
            assert diagonals==(0 if location=="outside" and point[0]==Q(2)
                               else 1 if location=="outside" else k)
            size=orbit_size(point)
            observed[location!="outside"]+=size*k*(k-1)//2
            rows.append([n,coxeter.serialize(point),location,k,diagonals,size])
        assert pairs==observed
        print("D",n,"all",len(points),"orbits verified",flush=True)
    with args.output.open("w",newline="") as f:
        writer=csv.writer(f,lineterminator="\n")
        writer.writerow(["rank","representative","location","line_multiplicity","diagonal_multiplicity","orbit_size"])
        writer.writerows(rows)


if __name__=="__main__":
    main()
