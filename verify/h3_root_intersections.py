#!/usr/bin/env python3
"""Complete chamber orbit catalogue of the icosidodecahedral H3 root system."""
import argparse
import csv
import importlib.util
import sys
from collections import Counter
from pathlib import Path

source=Path(__file__).with_name("coxeter_intersections.py")
spec=importlib.util.spec_from_file_location("h3_coxeter",source)
cox=importlib.util.module_from_spec(spec)
sys.modules[spec.name]=cox
spec.loader.exec_module(cox)


def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--output",type=Path,required=True)
    args=parser.parse_args()
    simples=cox.h3_simples()
    roots=cox.root_subsystem(simples)
    assert len(roots)==30
    candidates,pair_counts,tested=cox.local_pairs(roots,simples,120)
    points={cox.chamber(p,simples) for p in candidates}
    edge=cox.maximum(cox.dot(roots[0],r) for r in roots if r!=roots[0])
    assert all(sum(cox.dot(r,s)==edge for s in roots)==4 for r in roots)
    known=cox.describe("H3",points,roots,simples,(5,3),120,edge)
    cox.add_conjugate_orbits("H3",known,roots,simples)
    planes=cox.geometry.supporting_planes(roots)
    assert len(planes)==32
    assert Counter(sum(cox.dot(a,v)==b for v in roots) for a,b in planes)==Counter({3:20,5:12})
    totals=Counter()
    pairs=Counter()
    for p,row in known:
        signs=[(cox.dot(a,p)-b).sign() for a,b in planes]
        location="outside" if 1 in signs else "boundary" if 0 in signs else "interior"
        assert bool(row["inside_sphere"])==(location!="outside")
        row["location"]=location
        size=int(row["orbit_size"])
        k=int(row["line_multiplicity"])
        totals[location,k]+=size
        pairs[location!="outside"]+=size*k*(k-1)//2
    assert pairs==Counter({inside:sum(n for (rank,t),n in pair_counts.items() if t==inside)
                          for inside in (True,False)})
    with args.output.open("w",newline="") as f:
        writer=csv.DictWriter(f,fieldnames=list(known[0][1]),lineterminator="\n")
        writer.writeheader()
        writer.writerows(row for p,row in known)
    print("H3:",len(known),"orbits",tested,"pair orbits tested",totals,"pair check",pairs)


if __name__=="__main__":
    main()
