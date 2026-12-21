#!/usr/bin/env python3
"""Exact tests of the prime real-cyclotomic composition formula."""
import argparse
import csv
import importlib.util
import sys
from collections import Counter
from math import gcd,lcm
from pathlib import Path

source=Path(__file__).with_name("real_cyclotomic_intersections.py")
spec=importlib.util.spec_from_file_location("prime_composition_real",source)
real=importlib.util.module_from_spec(spec)
sys.modules[spec.name]=real
spec.loader.exec_module(real)


def generators(n,f,p):
    units=[u for u in range(1,n) if gcd(u,n)==1
           and u%f in (1,f-1) and u%p in (1,p-1)]
    return [u for u in real.generators(units,n) if u not in (1,n-1)]


def predict(n,f,p):
    e=gcd(n,lcm(f,6))
    base=real.expected(n,f)
    term=p if n%2 else 2*p
    i,x=real.ordinary_noncentral(term)
    # The examples use odd prime conductors, 9, or 8. Other real traces
    # are rational, or generate the maximal real field of conductor f.
    additional=int(real.base.sp.totient(f)) if f%2 else f//2-2
    horizontal=(2*(e%6==0)+additional*(e%lcm(2,f)==0)) if n%2==0 else 0
    extra=n*(p-1)//2*horizontal
    return Counter({True:base[True]+n//term*i+extra,False:base[False]+n//term*x+extra})


def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--output",type=Path,required=True)
    parser.add_argument("--extended",action="store_true")
    parser.add_argument("--bicubic-only",action="store_true")
    args=parser.parse_args()
    cases=[(5,7,35),(5,7,70),(8,7,56)]
    if args.extended:
        cases += [(7,11,77),(7,11,154)]
    if args.bicubic_only:
        f,p,n=9,7,126
        counts,_=real.exact_counts(n,lcm(f,p),automorphism_list=generators(n,f,p))
        totals=Counter()
        for (inside,k),value in counts.items():
            totals[inside]+=value
        assert totals==predict(n,f,p)
        with args.output.open("w",newline="") as stream:
            writer=csv.writer(stream,lineterminator="\n")
            writer.writerow(["polygon","inside","multiplicity","points"])
            writer.writerows([n,int(inside),k,v] for (inside,k),v in sorted(counts.items()))
        return
    rows=[]
    for f,p,n in cases:
        counts,primitive=real.exact_counts(n,lcm(f,p),automorphism_list=generators(n,f,p))
        actual=Counter()
        for (inside,k),value in counts.items():
            actual[inside]+=value
            rows.append([f,p,n,int(inside),k,value])
        assert actual==predict(n,f,p),(f,p,n,actual,predict(n,f,p))
        print(f,p,n,actual,primitive,flush=True)
    with args.output.open("w",newline="") as f:
        writer=csv.writer(f,lineterminator="\n")
        writer.writerow(["base_conductor","adjoined_prime","polygon","inside","multiplicity","points"])
        writer.writerows(rows)


if __name__=="__main__":
    main()
