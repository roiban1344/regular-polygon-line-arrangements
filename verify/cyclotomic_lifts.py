#!/usr/bin/env python3
"""Rational and quadratic-affine lifts of regular polygons in the H4 Coxeter plane."""
import argparse
import csv
import importlib.util
import sys
from collections import Counter, defaultdict
from itertools import combinations
from pathlib import Path

source=Path(__file__).with_name("120_cell_intersections.py")
spec=importlib.util.spec_from_file_location("polygon_spherical",source)
spherical=importlib.util.module_from_spec(spec)
sys.modules[spec.name]=spherical
spec.loader.exec_module(spherical)
cox=spherical.coxeter
dot=cox.dot


def coxeter_orbits():
    simple=cox.h4_simples()
    roots=set(cox.h4_roots())
    result=[]
    def transform(p):
        for a in simple:
            p=cox.reflect(p,a)
        return p
    while roots:
        a=min(roots,key=cox.coordinate_key)
        orbit=[a]
        b=transform(a)
        while b!=a:
            orbit.append(b)
            b=transform(b)
        assert len(orbit)==30 and set(orbit)<=roots
        roots.difference_update(orbit)
        result.append(orbit)
    assert len(result)==4
    return result


def polygon_counts(vertices):
    a=vertices[0]
    norm=dot(a,a)
    ai=[dot(a,c) for c in vertices]
    all_anchored=Counter()
    rational_anchored=Counter()
    for j,b in enumerate(vertices[1:],1):
        bj=[dot(b,c) for c in vertices]
        parameters=defaultdict(Counter)
        for group in spherical.affine_plane_groups(vertices,a,b):
            for c,d in combinations(group,2):
                result=cox.solve_pattern(norm,ai[j],dot(vertices[c],vertices[d]),
                                         ai[c],ai[d],bj[c],bj[d])
                if result is None:
                    continue
                t,s,inside,_=result
                parameters[t]["all"]+=1
                if not t.b and not s.b:
                    parameters[t]["rational"]+=1
        for t,counts in parameters.items():
            inside=t.sign()>0 and (cox.ONE-t).sign()>0
            all_anchored[inside,counts["all"]+1]+=1
            if counts["rational"]:
                rational_anchored[inside,counts["rational"]+1]+=1
    def total(anchored):
        result=Counter()
        for (inside,k),n in anchored.items():
            assert n*len(vertices)%(2*k)==0
            result[inside,k]=n*len(vertices)//(2*k)
        return result
    return total(all_anchored),total(rational_anchored)


def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--output",type=Path,required=True)
    args=parser.parse_args()
    orbits=coxeter_orbits()
    rows=[]
    for n in (3,5,6,10,15,30):
        models=[]
        for orbit in orbits:
            # A subgroup of order n in the cyclic group of order 30.
            polygon=orbit[::30//n]
            models.append(polygon_counts(polygon))
        assert all(m==models[0] for m in models)
        total,rational=models[0]
        for field,result in (("Q(sqrt(5))",total),("Q",rational)):
            for (inside,k),npoints in sorted(result.items()):
                rows.append([n,field,int(inside),k,npoints])
        print(n,"K",total,"Q",rational,flush=True)
    with args.output.open("w",newline="") as stream:
        writer=csv.writer(stream,lineterminator="\n")
        writer.writerow(["polygon","coefficient_field","inside","multiplicity","points"])
        writer.writerows(rows)


if __name__=="__main__":
    main()
