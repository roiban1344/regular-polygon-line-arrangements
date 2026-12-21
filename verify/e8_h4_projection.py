#!/usr/bin/env python3
"""Trace-form E8 model on two H4 shells and the lifting of H4 intersections.

The first real embedding of Q(sqrt(5))^4 is injective over Q. It sends every
E8 root to one of two concentric 600-cells, but it permits irrational chord
parameters which are not available in the original E8 arrangement.
"""
import argparse
import csv
import importlib.util
import sys
from collections import Counter, defaultdict, deque
from fractions import Fraction as F
from itertools import combinations
from pathlib import Path

source=Path(__file__).with_name("coxeter_intersections.py")
spec=importlib.util.spec_from_file_location("projection_coxeter",source)
cox=importlib.util.module_from_spec(spec)
sys.modules[spec.name]=cox
spec.loader.exec_module(cox)

Q, PHI, ZERO=cox.Q,cox.PHI,cox.ZERO
vector, dot, scale, add, sub=cox.vector,cox.dot,cox.scale,cox.add,cox.sub
ROOT=Path(__file__).resolve().parents[1]


def trace_form(a,b):
    value=dot(a,b)
    return 2*(value.a-value.b)


def e8_model():
    inner=[scale(v,Q(1)/2) for v in cox.h4_roots()]
    outer=[scale(v,PHI) for v in inner]
    roots=inner+outer
    assert len(set(roots))==240
    assert all(trace_form(r,r)==2 for r in roots)
    h4=[scale(v,Q(1)/2) for v in cox.h4_simples()]
    simple=h4+[scale(v,PHI) for v in h4]
    edges={(1,2),(2,3),(4,5),(5,6),(6,7),(0,5),(1,4)}
    for i,a in enumerate(simple):
        for j,b in enumerate(simple):
            expected=2 if i==j else -1 if tuple(sorted((i,j))) in edges else 0
            assert trace_form(a,b)==expected
    # The seven edges form the E8 diagram (arms of lengths 1, 2, 4).
    orbit={simple[0]}
    queue=deque(orbit)
    while queue:
        a=queue.popleft()
        for b in simple:
            image=sub(a,scale(b,Q(trace_form(a,b))))
            if image not in orbit:
                orbit.add(image)
                queue.append(image)
    assert orbit==set(roots)
    return inner,outer,h4


def chord_contributions(a,b):
    ab=trace_form(a,b)
    midpoint=scale(add(a,b),Q(1)/2)
    if ab==-2:
        assert a==scale(b,-1)
        return (vector((0,0,0,0)),scale(a,Q(1)/2),scale(b,Q(1)/2))
    if ab==-1:
        return (midpoint,
                scale(add(scale(a,2),b),Q(1)/3),
                scale(add(a,scale(b,2)),Q(1)/3),
                sub(scale(a,2),b),sub(scale(b,2),a))
    if ab==0:
        return (midpoint,)
    if ab==1:
        return (sub(scale(a,2),b),sub(scale(b,2),a),
                sub(scale(a,3),scale(b,2)),sub(scale(b,3),scale(a,2)))
    raise AssertionError((a,b,ab))


def lifted_counts(inner,outer):
    roots=inner+outer
    counts=defaultdict(Counter)
    for i,j in combinations(range(len(roots)),2):
        a,b=roots[i],roots[j]
        shell="inner" if j<120 else "outer" if i>=120 else "mixed"
        for p in chord_contributions(a,b):
            counts[p][shell]+=1
    assert not set(counts)&set(roots)
    expected={F(0):(1,120),F(1,2):(240,29),F(2,3):(6720,2),
              F(1):(2160,7),F(6):(6720,2),F(14):(13440,2)}
    result=Counter()
    for p,c in counts.items():
        q=trace_form(p,p)
        assert sum(c.values())==expected[q][1]
        result[q]+=1
    assert result==Counter({q:n for q,(n,m) in expected.items()})
    return counts


def parse_point(s):
    return tuple(cox.geometry.Quadratic(*(F(x) for x in coordinate.split(",")))
                 for coordinate in s.split(";"))


def projected_orbits(counts,inner,outer):
    with (ROOT/"data"/"coxeter-intersection-orbits.csv").open(newline="") as stream:
        rows=[r for r in csv.DictReader(stream) if r["solid"]=="600-cell"]
    results=[]
    totals=Counter()
    for row in rows:
        # The catalogue has circumradius 2, and the trace-form model uses 1.
        point=scale(parse_point(row["representative"]),Q(1)/2)
        c=counts.get(point,Counter())
        lift_norm=trace_form(point,point)
        vertex=point in inner or point in outer
        total=sum(c.values())
        size=int(row["orbit_size"])
        # A direct rational-parameter check of every inner-shell line.
        projected=0
        lift=0
        q=dot(point,point)
        for a in inner:
            direction=sub(a,point)
            b=add(point,scale(direction,(q-Q(1))/dot(direction,direction)))
            if b in inner and b!=a:
                projected+=1
                # b - a has a nonzero component. The ray parameter is in Q.
                direction=sub(b,a)
                idx=next(i for i,x in enumerate(direction) if x)
                t=(point[idx]-a[idx])/direction[idx]
                if not t.b:
                    assert not vertex
                    lift+=1
        assert projected==2*int(row["line_multiplicity"])
        if c:
            assert lift==2*c["inner"]
        else:
            assert lift<=2
        category=("outer_vertex" if vertex else "e8_intersection" if total else "projection_only")
        totals[category]+=size
        if lift>=4:
            totals["two_or_more_inner_e8_lines"]+=size
        results.append([row["orbit_id"],size,row["inside_sphere"],
                        row["squared_radius_a"],row["squared_radius_b"],
                        str(lift_norm),row["line_multiplicity"],lift//2,c["mixed"],
                        c["outer"],total,category])
    return results,totals


def h4_orbits_of_e8_points(counts):
    """Decompose the actual E8 intersection set under its H4 subgroup."""
    # Reflect in the four H4 simple root directions; these are rational-linear
    # orthogonal transformations for the trace form and exchange neither shell.
    simples=cox.h4_simples()
    remaining=set(counts)
    rows=[]
    while remaining:
        p=min(remaining,key=cox.coordinate_key)
        orbit={p}
        queue=deque([p])
        while queue:
            a=queue.popleft()
            for b in simples:
                image=cox.reflect(a,b)
                if image not in orbit:
                    orbit.add(image)
                    queue.append(image)
        assert orbit<=remaining
        remaining.difference_update(orbit)
        representative=cox.chamber(p,simples)
        fixed=tuple(i for i,a in enumerate(simples) if not dot(representative,a))
        order=cox.stabilizer_order(fixed,(5,3,3))
        assert order*len(orbit)==14400
        incidence=counts[p]
        assert all(counts[a]==incidence and trace_form(a,a)==trace_form(p,p) for a in orbit)
        q=dot(representative,representative)
        factor=""
        if len(fixed)==3:
            omitted=next(i for i in range(4) if i not in fixed)
            ray=cox.fundamental_ray(simples,omitted)
            i=next(i for i,x in enumerate(ray) if x)
            t=representative[i]/ray[i]
            assert scale(ray,t)==representative
            factor=f"{t.a},{t.b}"
        rows.append([str(trace_form(p,p)),len(orbit),
                     ";".join(str(i+1) for i in fixed),order,
                     str(q.a),str(q.b),cox.serialize(representative),factor,
                     incidence["inner"],incidence["mixed"],incidence["outer"]])
    rows.sort(key=lambda r:(F(r[0]),r[1],F(r[4]),F(r[5])))
    return rows


def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--shell-output",type=Path,required=True)
    parser.add_argument("--orbit-output",type=Path,required=True)
    parser.add_argument("--subgroup-output",type=Path,required=True)
    args=parser.parse_args()
    inner,outer,_=e8_model()
    counts=lifted_counts(inner,outer)
    shell_types=Counter()
    for p,c in counts.items():
        shell_types[trace_form(p,p),c["inner"],c["mixed"],c["outer"]]+=1
    with args.shell_output.open("w",newline="") as stream:
        writer=csv.writer(stream,lineterminator="\n")
        writer.writerow(["e8_squared_norm","inner_lines","mixed_lines","outer_lines","points"])
        for (q,a,b,c),n in sorted(shell_types.items()):
            writer.writerow([str(q),a,b,c,n])
    rows,totals=projected_orbits(counts,inner,outer)
    with args.orbit_output.open("w",newline="") as stream:
        writer=csv.writer(stream,lineterminator="\n")
        writer.writerow(["h4_orbit_id","points","inside_h4_sphere","h4_squared_norm_a","h4_squared_norm_b",
                         "e8_squared_norm","h4_projected_lines","rational_inner_lines","mixed_e8_lines",
                         "outer_e8_lines","total_e8_lines","lift_type"])
        writer.writerows(rows)
    subgroup=h4_orbits_of_e8_points(counts)
    with args.subgroup_output.open("w",newline="") as stream:
        writer=csv.writer(stream,lineterminator="\n")
        writer.writerow(["e8_squared_norm","h4_orbit_size","stabilizer_nodes","stabilizer_order",
                         "projected_squared_norm_a","projected_squared_norm_b","representative",
                         "fundamental_ray_scale","inner_lines","mixed_lines","outer_lines"])
        writer.writerows(subgroup)
    print("E8 exact shell incidence types:",len(shell_types))
    print("E8 intersection orbits under H4:",len(subgroup))
    print("H4 intersection classifications:",totals)
    for r in rows:
        if int(r[6])>=7:
            print("High multiplicity H4 orbit:",r)


if __name__=="__main__":
    main()
