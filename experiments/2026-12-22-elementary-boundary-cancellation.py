"""Endpoint cancellation for the elementary polygon intersection formula.

At a non-half-integral boundary phase, continue the family through the
collision and restore circular order by swapping the coincident endpoints.
The resulting family reverses the phase. The exact catalogue is checked
at the level of these pairs and divisor coefficients, with no residue scan.
"""
from collections import Counter, defaultdict
from dataclasses import dataclass
from fractions import Fraction as F
from math import gcd, lcm
from pathlib import Path
import argparse
import sys

CATALOGUE = Path(__file__).resolve().parents[1] / "papers/15-elementary-polygon-intersections/certificates"
sys.path.insert(0, str(CATALOGUE))
from verify import affine_coordinates, bezout_coefficients, complete, read, read_coefficients


@dataclass(frozen=True)
class Boundary:
    j: int
    divisor: int
    arcs: tuple[F, ...]
    inward: tuple[int, ...]
    phase: F


def endpoints(row):
    base, directions = affine_coordinates(row, 1)
    base, (direction,) = complete(base, directions)
    scale = lcm(*(x.denominator for x in direction))
    step = [int(scale * x) for x in direction]
    common = gcd(*step)
    step = [x // common for x in step]
    u = bezout_coefficients(step)
    shift = sum(a * b for a, b in zip(u, base))
    base = [a - shift * b for a, b in zip(base, step)]
    divisor = lcm(*(x.denominator for x in base))
    lower = max(-a / b for a, b in zip(base, step) if b > 0)
    upper = min(-a / b for a, b in zip(base, step) if b < 0)
    assert divisor == int(row["divisor"])
    assert lower < upper and upper - lower == F(row["upper"]) - F(row["lower"])
    assert (divisor * (lower - F(row["lower"]))).denominator == 1
    result = []
    for t, sign in ((lower, 1), (upper, -1)):
        arcs = tuple(a + t * b for a, b in zip(base, step))
        phase = (sign * divisor * t) % 1
        assert min(arcs) == 0 and sum(arcs) == 1
        assert lcm(*(a.denominator for a in arcs)) == divisor * phase.denominator
        result.append(Boundary(int(row["j"]), divisor, arcs,
                               tuple(sign * a for a in step), phase))
    return upper - lower, result


def continuation(boundary, side):
    """The negative continuation followed by swapping colliding neighbors."""
    j, d, arcs, inward, phase = (boundary.j, boundary.divisor, boundary.arcs,
                                 boundary.inward, boundary.phase)
    size = 2 * j
    zeros = [i for i, a in enumerate(arcs) if a == 0]

    def chord_partner(i):
        return (i + j) % size if side == "interior" else size - 1 - i

    pairs = {frozenset((i, (i + 1) % size)) for i in zeros}
    # The collision is either a collapsing chord (possibly two tangents),
    # or both ends of two coincident chords. Swapping the endpoints
    # preserves the matching.
    assert len(zeros) in (1, 2)
    assert len(set().union(*pairs)) == 2 * len(zeros)
    assert {frozenset(chord_partner(i) for i in pair) for pair in pairs} == pairs
    v = [-a for a in inward]
    for i in zeros:
        v[(i - 1) % size] += v[i]
        v[(i + 1) % size] += v[i]
        v[i] = -v[i]
    tangencies = sum(frozenset(chord_partner(i) for i in pair) == pair for pair in pairs)
    return Boundary(j, d, arcs, tuple(v), (-phase) % 1), (len(zeros), tangencies)


def add_poly(table, key, constant=0, linear=0, quadratic=0):
    old = table[key]
    table[key] = (old[0] + constant, old[1] + linear, old[2] + quadratic)


def analyse(side, directory=CATALOGUE):
    boundaries = Counter()
    lengths, point_counts, boundary_counts, planes = Counter(), Counter(), Counter(), Counter()
    for row in read(directory / f"{side}-contributions.csv"):
        j, d, w = int(row["j"]), int(row["divisor"]), int(row["weight"])
        dim = int(row["dimension"])
        if dim == 0:
            point_counts[j, d] += w
        elif dim == 2:
            planes[j, d] += w
        else:
            length, ends = endpoints(row)
            lengths[j, d] += w * length
            for end in ends:
                boundaries[end] += w
                boundary_counts[j, d * end.phase.denominator] += w

    pair_counts = Counter()
    for end, w in boundaries.items():
        if not w or end.phase in (0, F(1, 2)):
            continue
        partner, kind = continuation(end, side)
        assert partner != end and boundaries[partner] == w
        assert continuation(partner, side)[0] == end
        pair_counts[end.j, end.divisor * end.phase.denominator, kind] += w
    assert all(value % 2 == 0 for value in pair_counts.values())
    print(f"{side}: opposite-phase boundary pairs by (j, endpoint divisor, (collapsed arcs, tangencies))")
    print(dict(sorted((key, value // 2) for key, value in pair_counts.items())))

    # Coefficients: interval length, minus one half for either closed
    # endpoint on the lattice, plus the signed fixed-point terms.
    poly = defaultdict(lambda: (F(0), F(0), F(0)))
    fixed_correction, endpoint_correction = Counter(), Counter()
    for (j, d), w in point_counts.items():
        norm = 2 * j if side == "interior" else 2
        add_poly(poly, (j, d), constant=F(w, norm))
        fixed_correction[d] += (-1)**j * (j - 1) * F(w, norm)
    for (j, d), w in boundary_counts.items():
        norm = 2 * j if side == "interior" else 2
        add_poly(poly, (j, d), constant=-F(w, 2 * norm))
        endpoint_correction[d] -= (-1)**j * (j - 1) * F(w, 2 * norm)
    for (j, d), length in lengths.items():
        norm = 2 * j if side == "interior" else 2
        add_poly(poly, (j, d), linear=F(length, norm))
    for (j, d), w in planes.items():
        assert side == "interior" and j == 3 and d == 2
        # binomial(n/2-1,2) = n²/8-3n/4+1
        add_poly(poly, (j, d), F(w, 6), -F(w, 8), F(w, 48))
    if side == "exterior":
        add_poly(poly, (3, 1), F(13, 4), -2, F(3, 16))
        add_poly(poly, (3, 4), F(7, 4))
        add_poly(poly, (3, 6), 2)

    expected = read_coefficients(directory / f"{side}-coefficients.csv")
    for j in range(3, 8):
        target = expected[f"b{j}/n"]
        actual = {d: (*c, F(0)) for (k, d), c in poly.items() if j == k and any(c)}
        assert actual == target, (side, j, actual, target)
    print(f"{side}: all five moment polynomials agree coefficient by coefficient")
    print("d   fixed-point correction   interval-boundary correction   sum")
    for d in sorted(set(fixed_correction) | set(endpoint_correction)):
        if d >= 12:
            a, b = fixed_correction[d], endpoint_correction[d]
            print(f"{d:3} {str(a):>10} {str(b):>15} {str(a+b):>15}")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("directory", nargs="?", type=Path, default=CATALOGUE,
                        help="Directory containing the generated CSV certificates")
    args = parser.parse_args()
    analyse("interior", args.directory)
    analyse("exterior", args.directory)
