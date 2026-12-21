#!/usr/bin/env python3
"""Exact nonvertex intersections of vertex joins in the five Platonic solids.

Coordinates and calculations lie in Q(sqrt(5)); segment intersections are
distinguished as boundary or strict interior. Extended diagonal lines are
counted separately.
"""

import argparse
import csv
from collections import Counter, defaultdict
from dataclasses import dataclass
from fractions import Fraction as F
from itertools import combinations, product
from pathlib import Path


@dataclass(frozen=True)
class Quadratic:
    a: F = F(0)
    b: F = F(0)

    def __add__(self, other):
        other = field(other)
        return Quadratic(self.a+other.a,self.b+other.b)

    __radd__ = __add__

    def __neg__(self):
        return Quadratic(-self.a,-self.b)

    def __sub__(self, other):
        return self+(-field(other))

    def __mul__(self, other):
        other = field(other)
        return Quadratic(self.a*other.a+5*self.b*other.b,
                         self.a*other.b+self.b*other.a)

    __rmul__ = __mul__

    def __truediv__(self, other):
        other = field(other)
        value = self*Quadratic(other.a,-other.b)
        norm = other.a**2-5*other.b**2
        return Quadratic(value.a/norm,value.b/norm)

    def __bool__(self):
        return bool(self.a or self.b)

    def conjugate(self):
        return Quadratic(self.a,-self.b)

    def sign(self):
        a,b = self.a,self.b
        if not a:
            return (b>0)-(b<0)
        if not b or (a>0)==(b>0):
            return (a>0)-(a<0)
        comparison = (a*a>5*b*b)-(a*a<5*b*b)
        return comparison if a>0 else -comparison


def field(x):
    return x if isinstance(x,Quadratic) else Quadratic(F(x))


ZERO = field(0)
ONE = field(1)
PHI = Quadratic(F(1,2),F(1,2))


def vector(coords):
    return tuple(field(x) for x in coords)


def add(a,b):
    return tuple(x+y for x,y in zip(a,b))


def sub(a,b):
    return tuple(x-y for x,y in zip(a,b))


def scale(a,t):
    return tuple(x*t for x in a)


def dot(a,b):
    return sum((x*y for x,y in zip(a,b)),ZERO)


def cross(a,b):
    return tuple(a[i]*b[j]-a[j]*b[i] for i,j in ((1,2),(2,0),(0,1)))


def cyclic(v):
    return [v,v[1:]+v[:1],v[2:]+v[:2]]


def vertices():
    cube = [vector(v) for v in product((-1,1),repeat=3)]
    tetrahedron = [v for v in cube if v[0].a*v[1].a*v[2].a==1]
    octahedron = [vector(v) for s in (1,-1) for v in cyclic((s,0,0))]
    icosahedron = [vector(v) for s,t in product((-1,1),repeat=2)
                   for v in cyclic((0,s,t*PHI))]
    dodecahedron = cube+[vector(v) for s,t in product((-1,1),repeat=2)
                         for v in cyclic((0,s*(PHI-1),t*PHI))]
    return {'tetrahedron':tetrahedron,'cube':cube,'octahedron':octahedron,
            'dodecahedron':dodecahedron,'icosahedron':icosahedron}


def supporting_planes(V):
    planes = set()
    for a,b,c in combinations(V,3):
        normal = cross(sub(b,a),sub(c,a))
        if not any(normal):
            continue
        offset = dot(normal,a)
        signs = { (dot(normal,p)-offset).sign() for p in V }
        if 1 in signs and -1 in signs:
            continue
        if 1 in signs:
            normal,offset = scale(normal,-1),-offset
        k = next(t for t in normal if t)
        if k.sign()<0:
            k = -k
        planes.add((tuple(x/k for x in normal),offset/k))
    return planes


def intersection(a,b,c,d):
    v,w,diff = sub(b,a),sub(d,c),sub(c,a)
    normal = cross(v,w)
    if not any(normal) or dot(diff,normal):
        return None
    k = next(i for i,x in enumerate(normal) if x)
    t = cross(diff,w)[k]/normal[k]
    s = cross(diff,v)[k]/normal[k]
    P = add(a,scale(v,t))
    assert P==add(c,scale(w,s))
    inside_segments = (t.sign()>0 and (ONE-t).sign()>0 and s.sign()>0 and (ONE-s).sign()>0)
    return P,inside_segments


def catalogue(name,V):
    planes = supporting_planes(V)
    assert len(planes)=={'tetrahedron':4,'cube':6,'octahedron':8,'dodecahedron':12,'icosahedron':20}[name]
    chords = list(combinations(range(len(V)),2))
    faces = {i:{P for P in planes if dot(P[0],v)==P[1]} for i,v in enumerate(V)}
    edges = {L for L in chords if len(faces[L[0]]&faces[L[1]])>=2}
    assert len(edges)=={'tetrahedron':6,'cube':12,'octahedron':12,'dodecahedron':30,'icosahedron':30}[name]
    points = defaultdict(set)
    segment_points = set()
    for L,M in combinations(chords,2):
        if len(set(L+M))!=4:
            continue
        result = intersection(V[L[0]],V[L[1]],V[M[0]],V[M[1]])
        if result is None:
            continue
        P,inside = result
        points[P].update((L,M))
        if inside:
            segment_points.add(P)

    counts = Counter()
    radii = Counter()
    radius_squared = dot(V[0],V[0])
    assert all(dot(v,v)==radius_squared for v in V)

    def conjugate_point(P):
        if name not in ('icosahedron','dodecahedron'):
            return P
        x,y,z = (v.conjugate() for v in P)
        return scale((x,z,y),PHI if name=='icosahedron' else ONE)

    assert {conjugate_point(v) for v in V}==set(V)
    vertex_index = {v:i for i,v in enumerate(V)}
    conjugate_vertex = {i:vertex_index[conjugate_point(v)] for i,v in enumerate(V)}
    for P,lines in points.items():
        assert P not in V
        signs = [(dot(normal,P)-offset).sign() for normal,offset in planes]
        location = 'outside' if 1 in signs else ('face' if 0 in signs else 'interior')
        assert (P in segment_points)==(location!='outside')
        diagonals = lines-edges
        if location!='outside':
            assert lines==diagonals
            counts['segments',location,len(diagonals)] += 1
        if len(diagonals)>=2:
            counts['diagonal_lines',location,len(diagonals)] += 1
        counts['all_vertex_lines',location,len(lines)] += 1
        Q = conjugate_point(P)
        assert points[Q]=={tuple(sorted(conjugate_vertex[i] for i in L)) for L in lines}
        radius = dot(P,P)/radius_squared
        assert dot(Q,Q)/radius_squared==radius.conjugate()
        sphere_sides = {(radius-ONE).sign(),(radius.conjugate()-ONE).sign()}
        assert 0 not in sphere_sides
        sphere_type = ('mixed' if len(sphere_sides)==2 else
                       'both_inside' if -1 in sphere_sides else 'both_outside')
        radii[location,len(lines),radius.a,radius.b,sphere_type] += 1
    print(name,'edges',len(edges),'nonvertex segment intersections',
          {location:sum(c for (kind,loc,k),c in counts.items() if kind=='segments' and loc==location)
           for location in ('interior','face')})
    return counts,radii


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--output',type=Path,required=True)
    parser.add_argument('--radius-output',type=Path)
    args = parser.parse_args()
    with args.output.open('w',newline='') as f:
        writer=csv.writer(f,lineterminator='\n')
        writer.writerow(['solid','geometry','location','multiplicity','points'])
        radius_rows = []
        for name,V in vertices().items():
            counts,radii = catalogue(name,V)
            writer.writerows([name,*key,c] for key,c in sorted(counts.items()))
            radius_rows.extend([name,*key,c] for key,c in sorted(radii.items()))
    if args.radius_output:
        with args.radius_output.open('w',newline='') as f:
            writer=csv.writer(f,lineterminator='\n')
            writer.writerow(['solid','location','multiplicity','radius_squared_a',
                             'radius_squared_b','sphere_conjugate_type','points'])
            writer.writerows(radius_rows)


if __name__=='__main__':
    main()
