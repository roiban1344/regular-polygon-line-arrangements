"""Exact exploration of triangle ramification densities and chord configurations.

For a chord pair (0,x), (y,z), there is no crossing under any unit precisely
when y and z have identical strict-arc membership masks. It suffices to
consider x=gcd(x,n), since multiplying by units preserves this condition.

Angle triples in McMullen's normalized chamber with denominator <= D all
lift to chord pairs of primitive denominator at most 2D. The finite
enumeration excludes the explicitly verified affine hyperbolic families.

Usage:
    python3 verify/triangle_orbits.py --max-denominator 200
    python3 verify/triangle_orbits.py --variance 30 60 101
"""
from __future__ import annotations

import argparse
import csv
from collections import defaultdict
from fractions import Fraction as F
from itertools import combinations, permutations, product
from math import gcd, lcm
from pathlib import Path


def units(n):
    return [u for u in range(1, n) if gcd(u, n) == 1]


def crosses(n, x, y, z):
    return len({0, x, y, z}) == 4 and ((y < x) != (z < x))


def triangle_angles(x, y, z, n):
    """Integer numerators of the angle triple, with denominator n."""
    return x, y + z - x, n + y - z


def normalized_angles(a, n):
    """McMullen's chamber 0 <= a1 <= a2 <= a3, a2+a3 <= 1."""
    folded = tuple(min(v % (2*n), (-v) % (2*n)) for v in a)
    choices = set()
    for negate in ((), (0, 1), (0, 2), (1, 2)):
        b = tuple(sorted(n - v if i in negate else v
                         for i, v in enumerate(folded)))
        if b[1] + b[2] <= n:
            choices.add(b)
    assert len(choices) == 1, (a, n, choices)
    b = choices.pop()
    g = gcd(n, *b)
    return (n // g, *(v // g for v in b))


def chord_coordinates(a, shift):
    u, v, w = map(F, a)
    return u, (u+v+w-shift)/2, (u+v-w+shift)/2


def extended_gcd(a, b):
    if b == 0:
        return abs(a), 1 if a >= 0 else -1, 0
    g, x, y = extended_gcd(b, a % b)
    return g, y, x-(a//b)*y


def bezout(v):
    g, s, t = extended_gcd(v[0], v[1])
    h, p, q = extended_gcd(g, v[2])
    assert h == 1
    return p*s, p*t, q


def canonical_line(v, c):
    den = lcm(*(F(t).denominator for t in v))
    v = tuple(int(t*den) for t in v)
    g = gcd(*v)
    v = tuple(t//g for t in v)
    if next(t for t in v if t) < 0:
        v = tuple(-t for t in v)
    shift = sum(b*t for b,t in zip(bezout(v), c))
    return v, tuple((F(t)-k*shift) % 1 for k,t in zip(v,c))


def hyperbolic_families(offset, direction):
    """Pull back signed permutations of an affine hyperbolic triangle family."""
    result = set()
    for p in permutations(range(3)):
        for e in product((-1, 1), repeat=3):
            b = tuple(e[i]*offset[p[i]] for i in range(3))
            d = tuple(e[i]*direction[p[i]] for i in range(3))
            result.add(canonical_line(chord_coordinates(d, 0),
                                      chord_coordinates(b, 1)))
    return result


def relabel(line, p):
    v, c = line
    v, c = (0,) + v, (F(0),) + c
    return canonical_line(tuple(v[p[i]]-v[p[0]] for i in (1, 2, 3)),
                          tuple(c[p[i]]-c[p[0]] for i in (1, 2, 3)))


def family_orbits():
    relabelings = [p for p in permutations(range(4))
                   if set(p[:2]) in ({0, 1}, {2, 3})]
    first = ((1, -1, 0), (F(0), F(0), F(1, 2)))
    second = ((1, -1, 1), (F(0), F(0), F(1, 2)))
    a, b = ({relabel(line, p) for p in relabelings}
            for line in (first, second))
    assert len(a) == 4 and len(b) == 8 and not a & b
    assert a | b == hyperbolic_families((F(0), F(1,2), F(1,2)), (1,1,2))
    # The two additional directions are absent from the list in McMullen's
    # author-posted text. Verify every coset directly, below.
    c = hyperbolic_families((F(0), F(1,3), F(1,3)), (1,-1,1))
    d = hyperbolic_families((F(0), F(1,4), F(3,4)), (2,-3,-3))
    assert len(c) == 8 and len(d) == 12
    assert len(a|b|c|d) == 32
    return a, b, c, d


def check_continuous_family(line):
    """Exact circular order test on each interval between endpoint collisions."""
    from math import ceil, floor
    v, c = line
    v, c = (0,) + v, (F(0),) + c
    times = {F(0), F(1)}
    for i,j in combinations(range(4), 2):
        vel, start = v[i]-v[j], c[i]-c[j]
        if not vel:
            continue
        for k in range(ceil(min(start, start+vel)), floor(max(start, start+vel))+1):
            t = (k-start)/vel
            if 0 <= t <= 1:
                times.add(t)
    times = sorted(times)
    for left,right in zip(times, times[1:]):
        t = (left+right)/2
        x,y,z = ((v[i]*t+c[i])%1 for i in range(1,4))
        assert not crosses(1,x,y,z), (line,t,x,y,z)
    for u in units(lcm(*(t.denominator for t in c))):
        assert canonical_line(line[0], tuple(u*t for t in line[1])) in ALL_FAMILIES


def family_test(n):
    """Integer congruence tests for the normalized affine cosets at n."""
    tests = []
    for v, c in ALL_FAMILIES:
        if any(n*t % 1 for t in c):
            continue
        offset = tuple(int(n*t) for t in c)
        tests.append((v, offset, bezout(v)))
    return tests


def in_family(n, point, tests):
    for v, c, coeffs in tests:
        t = sum(k*(a-b) for k,a,b in zip(coeffs,point,c))
        if all((a-b-k*t) % n == 0 for a,b,k in zip(point,c,v)):
            return True
    return False


FAMILY_A, FAMILY_B, FAMILY_C, FAMILY_D = family_orbits()
ALL_FAMILIES = FAMILY_A | FAMILY_B | FAMILY_C | FAMILY_D


def exterior_seeds(n, reduce_x=True):
    """Yield primitive, nonparallel pairs with no crossing in any conjugate."""
    half_units = [u for u in units(n) if 2*u < n]
    inverses = [(u, pow(u, -1, n)) for u in half_units]
    xs = ([d for d in range(1, n) if n % d == 0] if reduce_x
          else range(1, n))
    for x in xs:
        masks = [0]*n
        for bit, (u, inv) in enumerate(inverses):
            flag = 1 << bit
            ux = u*x % n
            # Inverse image of the open arc (0,ux).
            for j in range(1, ux):
                masks[inv*j % n] |= flag
        buckets = defaultdict(list)
        for y in range(1, n):
            if y != x:
                buckets[masks[y]].append(y)
        for bucket in buckets.values():
            for y, z in combinations(bucket, 2):
                if gcd(n, x, y, z) == 1 and (y+z-x) % n:
                    yield x, y, z


def enumerate_sporadic(max_denominator):
    """Complete outside the four known chord families for the stated angle bound."""
    result = set()
    for n in range(3, 2*max_denominator+1):
        us = units(n)
        tests = family_test(n)
        for seed in exterior_seeds(n):
            if in_family(n, seed, tests):
                continue
            for u in us:
                v = tuple(u*a % n for a in seed)
                angle = normalized_angles(triangle_angles(*v, n), n)
                if angle[0] <= max_denominator:
                    result.add(angle)
        if n % 100 == 0:
            print(f"chord denominator <= {n}: {len(result)} triangle types outside the four families",
                  flush=True)
    return result


def checked_orbits(types):
    """Compress to Galois orbit representatives and check each triangle directly."""
    pending = set(types)
    result = []
    while pending:
        d, *a = min(pending)
        orbit = {normalized_angles(tuple(u*v for v in a), d)
                 for u in units(2*d)}
        assert orbit <= pending
        for D, *b in orbit:
            assert D == d and 0 < b[0] and sum(b) < D
            coords = tuple(t % 1 for t in chord_coordinates(
                tuple(F(v, D) for v in b), 1))
            n = lcm(*(t.denominator for t in coords))
            indices = tuple(int(n*t) for t in coords)
            assert len({0,*indices}) == 4 and (indices[1]+indices[2]-indices[0]) % n
            assert not in_family(n, indices, family_test(n))
        result.append((d, *a, len(orbit)))
        pending -= orbit
    return result


def covariance_numerator(n, u):
    """Count ordered (x,y,z) for which both a chord pair and its u-image cross."""
    floor_sum = 0
    count = 0
    for x in range(1, n):
        q, ux = divmod(u*x, n)
        both = (x-1)*(1-q) + 2*floor_sum
        only_first = x-1-both
        only_second = ux-1-both
        neither = n-2-both-only_first-only_second
        assert min(both, only_first, only_second, neither) >= 0
        count += 2*(both*neither + only_first*only_second)
        floor_sum += q
    return count


def variance(n):
    """Exact variance of the fraction of crossing conjugates over distinct 4-tuples."""
    us = units(n)
    sample_size = (n-1)*(n-2)*(n-3)
    second = F(sum(covariance_numerator(n, u) for u in us),
               len(us)*sample_size)
    return second-F(1, 9)


def compare_spherical_catalogue(path):
    """Identify the 30 four-endpoint types of Paper II in angle space."""
    expected = {
        (3,1,1,2), (5,1,1,4), (5,2,2,2), (6,2,2,3),
        (10,2,4,5), (12,3,3,8), (12,3,4,6), (15,3,3,10),
        (15,3,5,9), (15,3,5,10), (15,5,5,6), (15,5,6,9),
        (30,6,10,15), (30,10,12,15),
    }
    images = defaultdict(int)
    with path.open(encoding="utf-8") as stream:
        for row in csv.DictReader(stream):
            n,a,b,c,d = (int(row[k]) for k in ("d","g1","g2","g3","g4"))
            assert a+b+c+d == n
            angles = normalized_angles(triangle_angles(a+b,a,a+b+c,n),n)
            images[angles] += 1
    assert sum(images.values()) == 30 and set(images) == expected
    print("Paper II's 30 chord-pair types map to the 14 normalized spherical angle types")


def check_sevenfold_example():
    """The 21 chord pairs at one sevenfold point all have density 1/2."""
    lines = ((0,9),(1,11),(2,14),(3,18),(4,22),(5,25),(6,27))
    for (a,b),(c,d) in combinations(lines,2):
        x,y,z = ((i-a)%30 for i in (b,c,d))
        assert sum(crosses(30,*(u*i%30 for i in (x,y,z)))
                   for u in units(30)) == len(units(30))//2


def small_checks():
    check_sevenfold_example()
    for line in ALL_FAMILIES:
        check_continuous_family(line)
    for n in range(4, 15):
        us = units(n)
        pairs = [(x,y,z) for x in range(1,n)
                 for y,z in combinations(range(1,n),2) if x not in (y,z)]
        direct = {p for p in pairs
                  if gcd(n,*p) == 1 and (p[1]+p[2]-p[0]) % n
                  and not any(crosses(n, *(i*u % n for i in p)) for u in us)}
        assert set(exterior_seeds(n, reduce_x=False)) == direct
        reduced = {(x*u % n, *sorted((y*u % n,z*u % n)))
                   for x,y,z in exterior_seeds(n) for u in us}
        assert reduced == direct
        for u in us:
            literal = 2*sum(crosses(n,*p) and crosses(n,*(i*u % n for i in p))
                            for p in pairs)
            assert covariance_numerator(n,u) == literal
        densities = [F(sum(crosses(n,*(u*i % n for i in p)) for u in us),len(us))
                     for p in pairs]
        assert sum(densities)/len(densities) == F(1,3)
        assert sum((v-F(1,3))**2 for v in densities)/len(densities) == variance(n)
    print("Small-denominator checks passed", flush=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--max-denominator", type=int)
    parser.add_argument("--output", type=Path)
    parser.add_argument("--variance", type=int, nargs="+")
    parser.add_argument("--paper-ii-catalogue", type=Path)
    args = parser.parse_args()
    small_checks()
    if args.paper_ii_catalogue:
        compare_spherical_catalogue(args.paper_ii_catalogue)
    if args.max_denominator:
        result = sorted(enumerate_sporadic(args.max_denominator))
        orbits = checked_orbits(result)
        print(f"Angle denominator <= {args.max_denominator}: {len(result)} types outside the four families, {len(orbits)} Galois orbits")
        for cutoff in (100, 200, 300, 400, 500):
            if cutoff <= args.max_denominator:
                print(f"  <= {cutoff}: {sum(r[4] for r in orbits if r[0] <= cutoff)} types, "
                      f"{sum(r[0] <= cutoff for r in orbits)} Galois orbits")
        print("Largest denominators:", sorted({r[0] for r in orbits})[-12:])
        if args.output:
            with args.output.open("w", newline="", encoding="utf-8") as stream:
                writer = csv.writer(stream, lineterminator="\n")
                writer.writerow(("denominator", "a1", "a2", "a3", "orbit_size"))
                writer.writerows(orbits)
    if args.variance:
        for n in args.variance:
            var = variance(n)
            print(f"n={n}: variance={var} ({float(var):.8f}), phi*variance={float(var*len(units(n))):.6f}")


if __name__ == "__main__":
    main()
