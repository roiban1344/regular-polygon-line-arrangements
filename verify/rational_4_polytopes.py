#!/usr/bin/env python3
"""Orbit counts for the rational regular convex four-polytopes."""
import argparse
import csv
import importlib.util
import sys
from collections import Counter
from itertools import product
from pathlib import Path

source = Path(__file__).with_name("120_cell_intersections.py")
spec = importlib.util.spec_from_file_location("spherical_impl", source)
spherical = importlib.util.module_from_spec(spec)
sys.modules[spec.name] = spherical
spec.loader.exec_module(spherical)

coxeter = spherical.coxeter
Q, vector, dot = coxeter.Q, coxeter.vector, coxeter.dot


def signed_axes():
    return [vector(s if j==i else 0 for j in range(4)) for s in (-1,1) for i in range(4)]


def systems():
    b4 = [vector((1,-1,0,0)),vector((0,1,-1,0)),
          vector((0,0,1,-1)),vector((0,0,0,1))]
    f4 = [vector((0,1,-1,0)),vector((0,0,1,-1)),
          vector((0,0,0,1)),vector((Q(1)/2,-Q(1)/2,-Q(1)/2,-Q(1)/2))]
    signs = [vector(v) for v in product((-1,1),repeat=4)]
    octahedron_normals = signed_axes() + [coxeter.scale(v,Q(1)/2) for v in signs]
    yield "8-cell", vector((1,1,1,1)), b4, (3,3,4), 384, 16, signed_axes()
    yield "16-cell", vector((1,0,0,0)), b4, (3,3,4), 384, 8, signs
    yield "24-cell", vector((1,1,0,0)), f4, (3,4,3), 1152, 24, octahedron_normals


def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--output",type=Path,required=True)
    args=parser.parse_args()
    rows=[]
    for name,anchor,simples,labels,order,n,facet_normals in systems():
        vertices=sorted(spherical.point_orbit(anchor,simples),key=coxeter.coordinate_key)
        assert len(vertices)==n
        stabilizer=[a for a in simples if not dot(anchor,a)]
        points,pairs,_=spherical.anchored_catalogue(vertices,anchor,simples,stabilizer)
        edge_dot=coxeter.maximum(dot(anchor,v) for v in vertices if v!=anchor)
        known=coxeter.describe(name,points,vertices,simples,labels,order,edge_dot)
        offset={a:coxeter.maximum(dot(v,a) for v in vertices) for a in facet_normals}
        counts=Counter()
        observed=Counter()
        for i,(p,row) in enumerate(known,1):
            signs=[(dot(p,a)-offset[a]).sign() for a in facet_normals]
            location="outside" if 1 in signs else "face" if 0 in signs else "interior"
            assert (location!="outside")==bool(row["inside_sphere"])
            row["orbit_id"]=i
            row["location"]=location
            rows.append(row)
            k=row["line_multiplicity"]
            counts[location,k]+=row["orbit_size"]
            observed[bool(row["inside_sphere"])]+=row["orbit_size"]*k*(k-1)//2
        assert observed==pairs
        print(name,"orbits",len(known),"counts",sorted(counts.items()),flush=True)
    with args.output.open("w",newline="") as f:
        writer=csv.DictWriter(f,fieldnames=list(rows[0]),lineterminator="\n")
        writer.writeheader()
        writer.writerows(rows)


if __name__=="__main__":
    main()
