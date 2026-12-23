"""Reconstruct exterior pencils of any size from interior three-chord data.

An exterior triple in near-endpoint order (a,b,c,d,e,f) has the interior
arc list (a+f,e-a,a,b,d-b,b+c). Conversely, interior lists satisfying
h1>h3, h6>h4 map to finite exterior triples. Group them by h1,h2,h3:
the first two exterior secants are then fixed.

Only the interior arc catalogue is used to generate the exterior moments.
The exterior coefficient table and higher fixed arc lists are independent
verification targets.
"""
from collections import Counter, defaultdict
from fractions import Fraction as F
from itertools import accumulate, combinations, permutations
from math import ceil, comb, floor, gcd, lcm
from pathlib import Path
import argparse
import sys

CATALOGUE = Path(__file__).resolve().parents[1] / "papers/15-elementary-polygon-intersections/certificates"
sys.path.insert(0, str(CATALOGUE))
from verify import affine_coordinates, bezout_coefficients, complete, read, read_coefficients


def normalized_line(base, direction):
    scale = lcm(*(x.denominator for x in direction))
    v = [int(scale * x) for x in direction]
    g = gcd(*v)
    v = [x // g for x in v]
    u = bezout_coefficients(v)
    shift = sum(a*b for a, b in zip(u, base))
    b = tuple(a-shift*x for a, x in zip(base, v))
    lower = max(-a/x for a, x in zip(b, v) if x > 0)
    upper = min(-a/x for a, x in zip(b, v) if x < 0)
    assert lower < upper and all(a > 0 for a, x in zip(b, v) if x == 0)
    return b, tuple(v), lcm(*(a.denominator for a in b)), lower, upper


def load_interior_triples(catalogue_dir=CATALOGUE):
    fixed, lines, planes = [], [], []
    for row in read(catalogue_dir / "arc-catalogue.csv"):
        if row["side"] != "interior" or row["j"] != "3":
            continue
        dim = int(row["dimension"])
        base, dirs = affine_coordinates(row, dim)
        base, dirs = complete(base, dirs)
        if dim == 0:
            fixed.append((tuple(base), lcm(*(a.denominator for a in base))))
        elif dim == 1:
            lines.append(normalized_line(base, dirs[0]))
        else:
            assert dim == 2 and sum(base[::2]) == F(1, 2)
            assert all(sum(v[::2]) == 0 for v in dirs)
            orders = [order for order in permutations(range(3))
                      if all(tuple(v[2*i] for i in order) == tuple(v[1::2])
                             for v in [base, *dirs])]
            assert len(orders) == 1
            planes.append(orders[0])
    return fixed, lines, planes


def integer_triples(catalogue, n):
    fixed, lines, planes = catalogue
    result = set()
    for base, d in fixed:
        if n % d == 0:
            result.add(tuple(int(n*a) for a in base))
    for b, v, d, lower, upper in lines:
        if n % d:
            continue
        origin = tuple(int(n*a) for a in b)
        for t in range(floor(n*lower)+1, ceil(n*upper)):
            result.add(tuple(a+t*x for a, x in zip(origin, v)))
    if n % 2 == 0:
        for a in range(1, n//2-1):
            for b in range(1, n//2-a):
                odd = (a, b, n//2-a-b)
                for order in planes:
                    result.add(tuple(x for i in range(3) for x in (odd[i], odd[order[i]])))
    assert all(min(g) > 0 and sum(g) == n for g in result)
    return {g for g in result if g[:3] != g[3:]}


def interior_to_exterior(h):
    """The inverse arc transformation, on the eligible interior triples."""
    a, b = h[2], h[3]
    c, d, e, f = h[5]-b, h[4]+b, h[1]+a, h[0]-a
    if min(c, f) <= 0:
        return None
    return a, b, c, d, e, f


def group_extensions(triples):
    extensions = defaultdict(set)
    for h in triples:
        g = interior_to_exterior(h)
        if g is None:
            continue
        a, b, c, d, e, f = g
        assert e > a and d > b
        assert (a+f,e-a,a,b,d-b,b+c) == h
        n = sum(h)
        near2, far2, far1 = a, n-e-f, n-f
        near3, far3 = a+b, a+b+c
        assert near2 < near3 < far3 < far2 < far1 < n
        key = near2, far2, far1
        extensions[key].add((near3, far3))
    for extra in extensions.values():
        pairs = sorted(extra)
        assert all(a < b for a,b in pairs)
        assert all(a < c and d < b for (a,b),(c,d) in zip(pairs,pairs[1:]))
    return extensions


def moments(n, extensions):
    counts = Counter(len(pairs) for pairs in extensions.values())
    return {j: n*sum(number*comb(m, j-2) for m, number in counts.items() if m >= j-2)
            for j in range(3, 9)}, counts


def b2(n):
    # Two finite exterior secants are the two outer pairings of four
    # vertices, minus the parallel pairs.
    m = n//2
    parallel = n*comb(m, 2) if n % 2 else m*(comb(m, 2)+comb(m-1, 2))
    return 2*comb(n, 4)-parallel


def polynomial(table, n):
    return n*sum(sum(c*n**k for k, c in enumerate(cs))
                 for d, cs in table.items() if n % d == 0)


def near_fixed_pencils(n, j, extensions):
    """Each anchor is chosen first on the near side, with no duplicate cut."""
    result = set()
    for (a, far2, far1), pairs in extensions.items():
        for selected in combinations(sorted(pairs), j-2):
            positions = (0, a, *(p for p, _ in selected),
                         *(q for _, q in reversed(selected)), far2, far1)
            g = tuple(v-u for u, v in zip(positions, (*positions[1:], n)))
            # Retain primitive degree n only.
            if gcd(*g) == 1:
                result.add(g)
                result.add(g[j:]+g[:j])
    return result


def fixed_targets():
    targets = defaultdict(set)
    for row in read(CATALOGUE / "exterior-contributions.csv"):
        j,d = int(row["j"]),int(row["divisor"])
        if j < 4 or d < 30 or row["dimension"] != "0":
            continue
        assert row["weight"] == "1"
        b, _ = affine_coordinates(row, 0)
        g = tuple(int(d*x) for x in (*b, 1-sum(b)))
        targets[d,j].add(g)
    return targets


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("n", nargs="*", type=int,
                        default=[15, 18, 24, 30, 42, 60, 84, 90, 120, 210])
    args = parser.parse_args()
    catalogue = load_interior_triples()
    expected = read_coefficients(CATALOGUE / "exterior-coefficients.csv")
    targets = fixed_targets()
    for n in args.n:
        triples = integer_triples(catalogue, n)
        extensions = group_extensions(triples)
        observed, histogram = moments(n, extensions)
        exterior = b2(n)-n*(len(extensions)+histogram[1])
        for j, value in observed.items():
            correct = polynomial(expected[f"b{j}/n"], n) if n % 2 == 0 and j <= 7 else 0
            assert value == correct, (n, j, value, correct)
        correct = polynomial(expected["X/n"],n) if n % 2 == 0 else F(n*(n-1)*(n-3)*(2*n-7),24)
        assert exterior == correct, (n, exterior, correct)
        for j in range(4, 8):
            if (n,j) in targets:
                constructed = near_fixed_pencils(n, j, extensions)
                assert targets[n,j] <= constructed, (n,j,len(targets[n,j]-constructed))
        print(f"n={n:3} | {len(triples):6} interior triples | {len(extensions):5} anchors | "
              f"b3..b7/n={[observed[j]//n for j in range(3,8)]} | X={exterior}")


if __name__ == "__main__":
    main()
