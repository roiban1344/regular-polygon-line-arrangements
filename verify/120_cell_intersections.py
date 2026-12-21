#!/usr/bin/env python3
"""Exact vertex-join intersections in the 120-cell using a vertex stabilizer.

For a fixed chord, orthogonal projection along that chord groups the
remaining vertices by the affine planes containing them and the chord.
Only pairs within the same group can meet the chord.
"""
import argparse
import csv
import importlib.util
import sys
from collections import Counter, defaultdict, deque
from itertools import combinations
from pathlib import Path

source = Path(__file__).with_name("coxeter_intersections.py")
spec = importlib.util.spec_from_file_location("coxeter_impl", source)
coxeter = importlib.util.module_from_spec(spec)
sys.modules[spec.name] = coxeter
spec.loader.exec_module(coxeter)

Q, ONE, ZERO = coxeter.Q, coxeter.ONE, coxeter.ZERO
dot, add, sub, scale = coxeter.dot, coxeter.add, coxeter.sub, coxeter.scale


maximum = coxeter.maximum


def point_orbit(point, simples):
    orbit = {point}
    queue = deque([point])
    while queue:
        p = queue.popleft()
        for a in simples:
            image = coxeter.reflect(p,a)
            if image not in orbit:
                orbit.add(image)
                queue.append(image)
    return orbit


def vertex_pair_orbits(vertices, anchor, stabilizer):
    index = {v:i for i,v in enumerate(vertices)}
    remaining = set(range(len(vertices))) - {index[anchor]}
    while remaining:
        i = min(remaining)
        orbit = point_orbit(vertices[i],stabilizer)
        indices = {index[p] for p in orbit}
        assert indices <= remaining
        remaining.difference_update(indices)
        yield i,len(indices)


def affine_plane_groups(vertices, a, b):
    """Project along ab, then identify proportional nonzero vectors."""
    direction = sub(b,a)
    squared = dot(direction,direction)
    result = defaultdict(list)
    for i,v in enumerate(vertices):
        if v == a or v == b:
            continue
        difference = sub(v,a)
        projected = sub(scale(difference,squared),scale(direction,dot(direction,difference)))
        first = next(x for x in projected if x)
        key = tuple(x/first for x in projected)
        result[key].append(i)
    return result.values()


def anchored_catalogue(vertices, anchor, simples, vertex_stabilizer):
    radius = dot(anchor,anchor)
    ai = {i:dot(anchor,v) for i,v in enumerate(vertices)}
    found = set()
    weighted_pairs = Counter()
    pair_rows = []
    for bi,size in vertex_pair_orbits(vertices,anchor,vertex_stabilizer):
        b = vertices[bi]
        ab = ai[bi]
        direction = sub(b,anchor)
        bj = {j:dot(b,v) for j,v in enumerate(vertices)}
        groups = affine_plane_groups(vertices,anchor,b)
        parameters = set()
        counts = Counter()
        candidates = 0
        for group in groups:
            for ci,di in combinations(group,2):
                c,d = vertices[ci],vertices[di]
                candidates += 1
                result = coxeter.solve_pattern(radius,ab,dot(c,d),ai[ci],ai[di],bj[ci],bj[di])
                if result is None:
                    continue
                t,s,inside,rank = result
                parameters.add(t)
                counts[inside] += 1
        for t in parameters:
            point = add(anchor,scale(direction,t))
            found.add(coxeter.chamber(point,simples))
        for inside,n in counts.items():
            weighted_pairs[inside] += n*size*len(vertices)
        pair_rows.append([str(ab.a),str(ab.b),size,candidates,counts[True],counts[False],len(parameters)])
        print("anchor orbit",len(pair_rows),"size",size,"candidates",candidates,
              "intersections",sum(counts.values()),"chamber points so far",len(found),flush=True)
    assert sum(row[2] for row in pair_rows) == len(vertices)-1
    assert all(n%4==0 for n in weighted_pairs.values())
    return found,Counter({k:n//4 for k,n in weighted_pairs.items()}),pair_rows


def add_galois(known, vertices, simples, vertex):
    def raw_conjugate(point):
        x,y,z,w = (t.conjugate() for t in point)
        return (x,y,w,z)

    image = coxeter.chamber(raw_conjugate(vertex),simples)
    first = next(i for i,x in enumerate(vertex) if x)
    factor = vertex[first]/image[first]
    assert scale(image,factor) == vertex
    assert {scale(raw_conjugate(v),factor) for v in vertices} == set(vertices)
    radius = dot(vertex,vertex)
    index = {p:r for p,r in known}
    for i,(_,r) in enumerate(known,1):
        r["orbit_id"] = i
    for p,row in known:
        image = coxeter.chamber(scale(raw_conjugate(p),factor),simples)
        other = index[image]
        assert other["orbit_size"] == row["orbit_size"]
        assert other["line_multiplicity"] == row["line_multiplicity"]
        assert dot(image,image)/radius == (dot(p,p)/radius).conjugate()
        row["conjugate_orbit_id"] = other["orbit_id"]
        row["sphere_type"] = ("mixed" if row["inside_sphere"] != other["inside_sphere"]
                              else "both_inside" if row["inside_sphere"] else "both_outside")
    assert all(known[r["conjugate_orbit_id"]-1][1]["conjugate_orbit_id"] == r["orbit_id"] for _,r in known)
    return factor


def hull_locations(known, vertices, roots):
    offset = maximum(dot(v,roots[0]) for v in vertices)
    assert all(maximum(dot(v,r) for v in vertices) == offset for r in roots)
    assert all(sum(dot(v,r)==offset for v in vertices)==20 for r in roots)
    for p,row in known:
        maximum_dot = maximum(dot(p,r) for r in roots)
        relation = (maximum_dot-offset).sign()
        row["location"] = "outside" if relation>0 else "face" if relation==0 else "interior"
        assert (relation<=0) == bool(row["inside_sphere"])


def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--output",type=Path,required=True)
    parser.add_argument("--pair-output",type=Path,required=True)
    args=parser.parse_args()
    simples=coxeter.h4_simples()
    vertex=coxeter.fundamental_ray(simples,0)
    vertices=sorted(point_orbit(vertex,simples),key=coxeter.coordinate_key)
    assert len(vertices)==600 and all(dot(v,v)==dot(vertex,vertex) for v in vertices)
    points,pair_counts,pair_rows=anchored_catalogue(vertices,vertex,simples,simples[1:])
    edge_dot=maximum(dot(vertex,v) for v in vertices if v!=vertex)
    assert sum(dot(vertex,v)==edge_dot for v in vertices)==4
    known=coxeter.describe("120-cell",points,vertices,simples,(5,3,3),14400,edge_dot)
    observed=Counter()
    for _,r in known:
        k=r["line_multiplicity"]
        observed[bool(r["inside_sphere"])]+=r["orbit_size"]*k*(k-1)//2
    assert observed==pair_counts
    factor=add_galois(known,vertices,simples,vertex)
    hull_locations(known,vertices,coxeter.h4_roots())
    with args.output.open("w",newline="") as f:
        writer=csv.DictWriter(f,fieldnames=list(known[0][1]),lineterminator="\n")
        writer.writeheader()
        writer.writerows(r for _,r in known)
    with args.pair_output.open("w",newline="") as f:
        writer=csv.writer(f,lineterminator="\n")
        writer.writerow(["anchor_scalar_product_a","anchor_scalar_product_b","orbit_size",
                         "candidate_pairs","interior_chord_pairs","exterior_chord_pairs","intersection_parameters"])
        writer.writerows(pair_rows)
    counts=Counter()
    for _,r in known:
        counts[r["location"],r["line_multiplicity"]]+=r["orbit_size"]
    print("120-cell: conjugate scale",factor,"pair counts",pair_counts,flush=True)
    print("120-cell:",len(known),"orbits; orbit-weighted counts",sorted(counts.items()),flush=True)


if __name__=="__main__":
    main()
