"""Symbolic exterior count using only the interior triple catalogue.

Project eligible interior triples onto the first three arcs. Five plane
types give the elementary composition baseline. Group projected lines,
split at their boundary and intersection points, and count subsets of
distinct completion maps on the remaining open intervals. This retains
primitive lattice conditions of all selected completions at once.
"""
from collections import Counter, defaultdict
from dataclasses import dataclass
from fractions import Fraction as F
from itertools import combinations
from math import gcd, lcm
from pathlib import Path
import argparse
import csv
import runpy

ROOT = Path(__file__).resolve().parents[1]
M = runpy.run_path(str(ROOT / "experiments/2026-12-22-elementary-exterior-from-interior.py"))
bezout = M["bezout_coefficients"]


def dot(a, b):
    return sum(x*y for x, y in zip(a, b))


def at(b, v, t):
    return tuple(x+t*y for x, y in zip(b, v))


def den(p):
    return lcm(*(x.denominator for x in p))


def primitive(v):
    scale = den(v)
    w = tuple(int(scale*x) for x in v)
    common = gcd(*w)
    w = tuple(x//common for x in w)
    if next(x for x in w if x) < 0:
        w = tuple(-x for x in w)
    return w, dot(bezout(w), v)


def canonical_line(b, v):
    w, scale = primitive(v)
    shift = dot(bezout(w), b)
    return at(b, w, -shift), w, shift, scale


def eligible(h):
    return min(h) > 0 and h[0] > h[2] and h[5] > h[3]


def eligible_interval(b, v):
    conditions = [*zip(b, v), (b[0]-b[2], v[0]-v[2]), (b[5]-b[3], v[5]-v[3])]
    if any(x <= 0 and y == 0 for x, y in conditions):
        return None
    lo = max(-x/y for x, y in conditions if y > 0)
    hi = min(-x/y for x, y in conditions if y < 0)
    return (lo, hi) if lo < hi else None


@dataclass(frozen=True)
class Sheet:
    b: tuple
    v: tuple
    lo: F
    hi: F
    plane: bool = False

    def value(self, t):
        return at(self.b, self.v, t)

    def contains(self, t):
        return self.lo < t < self.hi


def active_unique(sheets, t):
    result = {}
    for s in sheets:
        if s.contains(t):
            key = (s.b, s.v)
            result[key] = result.get(key, False) or s.plane
    return result


def plane_completion(p, order, linear=False):
    # The odd arcs are p1,p3,1/2-p1-p3. The even arcs are a permutation.
    a,c = p[0],p[2]
    odd = (a,c, -(a+c) if linear else F(1,2)-a-c)
    return tuple(x for i in range(3) for x in (odd[i],odd[order[i]]))


def plane_values(p, orders):
    return {h for order in orders if (h := plane_completion(p,order))[:3] == p and eligible(h)}


def parameter(p, line):
    b, v = line
    i = next(i for i, x in enumerate(v) if x != 0)
    t = (p[i]-b[i])/v[i]
    return t if at(b,v,t) == p else None


def common_point(line, other):
    b,v = line
    c,w = other
    for i,j in combinations(range(3),2):
        det = v[j]*w[i]-v[i]*w[j]
        if det:
            t = ((c[j]-b[j])*w[i]-(c[i]-b[i])*w[j])/det
            p = at(b,v,t)
            s = parameter(p,other)
            return (p,t,s) if s is not None else None
    return None


def coincidence(s,r):
    for a,b,c,d in zip(s.b,r.b,s.v,r.v):
        if c != d:
            t = (b-a)/(c-d)
            return t if s.value(t) == r.value(t) else None
    return None


def combined_interval(functions, lo, hi):
    b = tuple(x for u,_ in functions for x in u)
    v = tuple(x for _,u in functions for x in u)
    origin,w,shift,scale = canonical_line(b,v)
    a,c = sorted((shift+scale*lo,shift+scale*hi))
    return den(origin),a,c


def prepare(catalogue_dir):
    fixed, lines, orders = M["load_interior_triples"](catalogue_dir)
    anchors = defaultdict(set)
    for h,_ in fixed:
        if eligible(h):
            anchors[h[:3]].add(h)
    groups = defaultdict(list)
    for b,v,*_ in lines:
        if eligible_interval(b,v) is None:
            continue
        assert any(v[:3])
        p,w,shift,scale = canonical_line(b[:3],v[:3])
        full_v = tuple(F(x)/scale for x in v)
        full_b = at(b,full_v,-shift)
        lo,hi = eligible_interval(full_b,full_v)
        groups[p,w].append(Sheet(full_b,full_v,lo,hi))
    return anchors,groups,orders


def compute(catalogue_dir=M["CATALOGUE"]):
    fixed, groups, orders = prepare(catalogue_dir)
    original = {line:tuple(sheets) for line,sheets in groups.items()}
    breakpoints = {line:set() for line in groups}
    events = set(fixed)

    for line,sheets in groups.items():
        p,w = line
        knots = breakpoints[line]
        for order in orders:
            wq = tuple(F(x) for x in w)
            b = plane_completion(p,order)
            v = plane_completion(wq,order,linear=True)
            intercept,slope = b[1]-p[1],v[1]-w[1]
            if slope:
                knots.add(-intercept/slope)
            elif intercept == 0:
                bounds = eligible_interval(b,v)
                if bounds:
                    sheets.append(Sheet(b,v,*bounds,plane=True))
        for sheet in sheets:
            knots.update((sheet.lo,sheet.hi))
        for s,r in combinations(sheets,2):
            t = coincidence(s,r)
            if t is not None and s.contains(t) and r.contains(t):
                knots.add(t)

    for line,other in combinations(groups,2):
        hit = common_point(line,other)
        if hit is not None:
            p,t,s = hit
            if (any(q.lo <= t <= q.hi for q in original[line]) and
                any(q.lo <= s <= q.hi for q in original[other])):
                breakpoints[line].add(t)
                breakpoints[other].add(s)

    # A fixed configuration is an event on every line that contains it.
    for p in fixed:
        for line,sheets in original.items():
            t = parameter(p,line)
            if t is not None and any(s.lo <= t <= s.hi for s in sheets):
                breakpoints[line].add(t)

    interval_terms, point_terms = Counter(),Counter()
    for line,sheets in groups.items():
        p,w = line
        knots = sorted(breakpoints[line])
        events.update(at(p,w,t) for t in knots
                      if any(s.lo <= t <= s.hi for s in original[line]))
        for lo,hi in zip(knots,knots[1:]):
            active = active_unique(sheets,(lo+hi)/2)
            if not active or all(active.values()):
                continue
            assert sum(active.values()) <= 1
            for k in range(1,len(active)+1):
                for selected in combinations(active,k):
                    if k == 1 and active[selected[0]]:
                        continue
                    d,a,b = combined_interval(selected,lo,hi)
                    interval_terms[k,d,a,b] += 1

    # Evaluate each special anchor exactly once, including coincidences
    # of completion graphs and transversal intersections with a plane.
    for p in events:
        planes = plane_values(p,orders)
        assert len(planes) <= 1
        complete = set(fixed.get(p,())) | planes
        for line,sheets in original.items():
            t = parameter(p,line)
            if t is not None:
                complete.update(s.value(t) for s in sheets if s.contains(t))
        for k in range(1,len(complete)+1):
            for selected in combinations(sorted(complete),k):
                if k == 1 and selected[0] in planes:
                    continue
                point_terms[k,lcm(*(den(h) for h in selected))] += 1

    print(f"{len(fixed)} fixed anchors, {len(groups)} projected lines; {len(events)} event anchors")
    print(f"{sum(interval_terms.values())} open strata contributions, {sum(point_terms.values())} point contributions")
    return interval_terms,point_terms


def verify_coefficients(intervals,points,catalogue_dir=M["CATALOGUE"]):
    # An open interval contributes length*n, two half-endpoints, and odd
    # phase functions. Artificial cuts are accounted for by the events.
    phases = defaultdict(Counter)
    coeff = defaultdict(lambda:[F(0),F(0),F(0)])
    for (k,d,a,b),weight in intervals.items():
        coeff[k,d][1] += weight*(b-a)
        coeff[k,lcm(d,a.denominator)][0] -= F(weight,2)
        coeff[k,lcm(d,b.denominator)][0] -= F(weight,2)
        phases[k,d][(d*a)%1] += weight
        phases[k,d][(-d*b)%1] += weight
    for (k,d),c in phases.items():
        assert all(c[t] == c[(-t)%1] for t in c), (k,d,c)
    for (k,d),weight in points.items():
        assert d % 6 == 0
        coeff[k,d][0] += weight
    # Five plane types: 3 choices of the middle gap when all three odd
    # arcs differ, 1 when the third equals either of the ordered pair.
    # They contribute (on even n) 3n²/16-2n+13/4+7δ4/4+2δ6.
    for i,c in enumerate((F(13,4),F(-2),F(3,16))):
        coeff[1,1][i] += c
    coeff[1,4][0] += F(7,4)
    coeff[1,6][0] += 2
    expected = M["read_coefficients"](catalogue_dir/"exterior-coefficients.csv")
    final = defaultdict(lambda:[F(0),F(0),F(0),F(0)])
    final[1] = [F(-1),F(17,12),F(-5,8),F(1,12)]
    for k in range(1,7):
        actual = {d:(*v,F(0)) for (r,d),v in coeff.items() if r == k and any(v)}
        target = expected.get(f"b{k+2}/n",{})
        assert actual == target, (k,actual,target)
        print(f"b{k+2} / n: {len(actual)} divisor coefficients matched")
        for d,v in actual.items():
            for i,c in enumerate(v):
                final[d][i] += (-1)**k*(k+1)*c
    assert {d:tuple(v) for d,v in final.items() if any(v)} == expected["X/n"]
    print("X / n: all final divisor coefficients matched")
    return coeff,final


def export(directory, intervals, points, coeff, final):
    with (directory/"anchor-contributions.csv").open("w",newline="",encoding="utf-8") as f:
        w = csv.writer(f,lineterminator="\n")
        w.writerow(("later_chords","dimension","divisor","lower","upper","weight"))
        for (k,d,a,b),weight in sorted(intervals.items()):
            w.writerow((k,1,d,a,b,weight))
        for (k,d),weight in sorted(points.items()):
            w.writerow((k,0,d,"","",weight))
    with (directory/"anchor-coefficients.csv").open("w",newline="",encoding="utf-8") as f:
        w = csv.writer(f,lineterminator="\n")
        w.writerow(("quantity","divisor","constant","n","n_squared","n_cubed"))
        for (k,d),v in sorted(coeff.items()):
            if any(v):
                w.writerow((f"b{k+2}/n",d,*v,0))
        for d,v in sorted(final.items()):
            if any(v):
                w.writerow(("X/n",d,*v))


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--catalogue",type=Path,default=M["CATALOGUE"])
    parser.add_argument("--output",type=Path)
    args = parser.parse_args()
    terms = compute(args.catalogue)
    tables = verify_coefficients(*terms,args.catalogue)
    if args.output:
        args.output.mkdir(parents=True,exist_ok=True)
        export(args.output,*terms,*tables)
