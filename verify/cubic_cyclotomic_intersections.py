#!/usr/bin/env python3
"""Exact base counts for the two mixed conductor-63 real cyclic cubic fields."""
import argparse
import csv
import importlib.util
import sys
from collections import Counter
from math import gcd
from pathlib import Path

source=Path(__file__).with_name("real_cyclotomic_intersections.py")
spec=importlib.util.spec_from_file_location("cubic_real",source)
real=importlib.util.module_from_spec(spec)
sys.modules[spec.name]=real
spec.loader.exec_module(real)


def mixed_generators(n,sign):
    log7={pow(3,i,7):i%3 for i in range(6)}
    log9={pow(2,i,9):i%3 for i in range(6)}
    group=[u for u in range(1,n) if gcd(u,n)==1 and
           (log7[u%7]+sign*log9[u%9])%3==0]
    assert n%63==0
    return [u for u in real.generators(group,n) if u not in (1,n-1)]


def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--output",type=Path,required=True)
    parser.add_argument("--primitive-output",type=Path,required=True)
    args=parser.parse_args()
    rows=[]
    primitive_rows=[]
    for sign in (1,-1):
        for n in (63,126):
            group=mixed_generators(n,sign)
            counts,primitive=real.exact_counts(n,63,automorphism_list=group)
            totals=Counter()
            for (inside,k),points in counts.items():
                totals[inside]+=points
                rows.append([sign,n,int(inside),k,points])
            for (inside,k,divisor),points in primitive.items():
                primitive_rows.append([sign,n,int(inside),k,divisor,points])
            print(sign,n,group,totals,counts,primitive,flush=True)
    header=["character_sign","polygon","inside","multiplicity"]
    with args.output.open("w",newline="") as f:
        writer=csv.writer(f,lineterminator="\n")
        writer.writerow(header+["points"])
        writer.writerows(rows)
    with args.primitive_output.open("w",newline="") as f:
        writer=csv.writer(f,lineterminator="\n")
        writer.writerow(header+["minimal_polygon_0_for_center","points"])
        writer.writerows(primitive_rows)


if __name__=="__main__":
    main()
