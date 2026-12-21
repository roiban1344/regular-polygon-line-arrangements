#!/usr/bin/env python3
"""Exact finite-base intersection counts for real quadratic coefficient fields."""
import argparse
import csv
import importlib.util
import sys
from collections import Counter
from math import lcm
from pathlib import Path

source=Path(__file__).with_name("real_cyclotomic_intersections.py")
spec=importlib.util.spec_from_file_location("real_cyclotomic",source)
real=importlib.util.module_from_spec(spec)
sys.modules[spec.name]=real
spec.loader.exec_module(real)


def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--output",type=Path,required=True)
    parser.add_argument("--primitive-output",type=Path,required=True)
    parser.add_argument("--extended",action="store_true")
    args=parser.parse_args()
    # Nontrivial real quadratic fields with squarefree d dividing 30.
    discriminants=[5,8,12,24,40,60,120]
    cases=[(d,n) for d in discriminants for n in sorted({d,lcm(d,6)})]
    if args.extended:
        cases += [(28,84),(21,42),(13,78),(56,168)]
    rows=[]
    primitive_rows=[]
    for d,n in cases:
        counts,primitive=real.exact_counts(n,d,quadratic=True)
        totals=Counter()
        for (inside,k),points in counts.items():
            totals[inside]+=points
            rows.append([d,n,int(inside),k,points])
        if d in (28,21,13,56):
            assert totals==Counter({True:(n%2==0)+2*n*(n%6==0),False:3*n*(n%6==0)})
        for (inside,k,divisor),points in primitive.items():
            primitive_rows.append([d,n,int(inside),k,divisor,points])
        print(d,n,totals,counts,primitive,flush=True)
    header=["discriminant","polygon","inside","multiplicity"]
    with args.output.open("w",newline="") as stream:
        writer=csv.writer(stream,lineterminator="\n")
        writer.writerow(header+["points"])
        writer.writerows(sorted(rows))
    with args.primitive_output.open("w",newline="") as stream:
        writer=csv.writer(stream,lineterminator="\n")
        writer.writerow(header+["minimal_polygon_0_for_center","points"])
        writer.writerows(sorted(primitive_rows))


if __name__=="__main__":
    main()
