"""Construct the isolated three-chord configurations of denominators 90, 210.

Build the twelve direction relations from regular pentagons, heptagons and
triangles. Each valid signed interior partition gives 3!² interior arc
lists and, together with its reflected signs, 2·3² exterior arc lists.
Compare the resulting sets with the independent exact arc catalogue.
"""
import argparse
from collections import Counter
from fractions import Fraction as F
from itertools import permutations, product
from math import lcm
from pathlib import Path
import sys

CATALOGUE = Path(__file__).resolve().parents[1] / "papers/15-elementary-polygon-intersections/certificates"
sys.path.insert(0, str(CATALOGUE))
from verify import affine_coordinates, read


def unsigned(x):
    return min(x % 2, (-x) % 2)


def mirror_angles(directions):
    counts = Counter(unsigned(a) for a in directions)
    assert all(count % 2 == 0 for count in counts.values())
    return tuple(sorted(a for a, count in counts.items() for _ in range(count // 2)))


def pentagon(detoured):
    result = []
    for i in range(5):
        edge = F(2*i, 5)
        if i in detoured:
            result.extend((edge - F(1, 3), edge + F(1, 3)))
        else:
            result.append(edge)
    return result


def angle_families_210():
    # Replace the heptagon's direction zero with the six other edges of
    # a reflected seven-step chain built from a pentagon and two triangles.
    result = set()
    for i in (1, 2):
        detour = pentagon({i, 5-i})
        detour.remove(F(0))
        directions = [F(2*j, 7) for j in range(1, 7)] + [a+1 for a in detour]
        for flip in (0, 1):
            result.add(mirror_angles([a+flip for a in directions]))
    return result


def angle_families_90():
    # A pentagon with one equilateral detour and two reflected triangles.
    result = set()
    for flip in (0, 1):
        fixed = mirror_angles([a+flip for a in pentagon({0})])
        for signs in product((-1, 1), repeat=3):
            constant = sum(a*s for a, s in zip(fixed, signs))
            t = ((1-constant)/3) % F(2, 3)
            result.add(tuple(sorted((*fixed, *(unsigned(t+F(2*j, 3)) for j in range(3))))))
    return result


def signed_residues(angles):
    assert len(set(angles)) == 6 and all(0 < a < 1 for a in angles)
    return {tuple((F(1, 2)+s*a) % 2 for a, s in zip(angles, signs))
            for signs in product((-1, 1), repeat=6)
            if sum(a*s for a, s in zip(angles, signs)) % 2 == 1}


def interior_partition(residues):
    # In a valid partition the first three points lie strictly nearer zero
    # than the other three, by the two-cluster lemma in the note.
    order = sorted(range(6), key=lambda i: unsigned(residues[i]))
    A, B = tuple(order[:3]), tuple(order[3:])
    a = tuple(residues[i] if residues[i] < 1 else residues[i]-2 for i in A)
    b = tuple(residues[i]-1 for i in B)
    if sum(a)+sum(b) != 1 or min(sum(a)-x for x in a) <= 0 or min(sum(b)-x for x in b) <= 0:
        return None
    return A, B, a, b


def interior_arcs(a, b):
    for a_order in permutations(a):
        for b_order in permutations(b):
            yield tuple(x for u, v in zip(a_order, b_order)
                        for x in ((sum(a)-u)/2, (sum(b)-v)/2))


def exterior_arcs(residues, A, B):
    for i, j in product(A, B):
        negative = {i, j}
        points = sorted((((-r) % 2 if k in negative else r), k in negative)
                        for k, r in enumerate(residues))
        assert len({r for r, _ in points}) == 6
        cuts = []
        for cut in range(6):
            order = points[cut:] + [(r+2, neg) for r, neg in points[:cut]]
            if not (order[1][1] and order[4][1]):
                continue
            total = sum(-r if neg else r for r, neg in order)
            assert total.denominator == 1 and total % 2 == 0
            if total % 4 != 0:
                continue
            y = [r-total/2 for r, _ in order]
            delta = [(v-u)/2 for u, v in zip(y, y[1:]+[y[0]+2])]
            # The sorted auxiliary circle has gap order 1,4,3,2,5,6.
            cuts.append(tuple(delta[k] for k in (0, 3, 2, 1, 4, 5)))
        assert len(cuts) == 1
        yield cuts[0]


def construct(angular_families, d):
    inside, outside = set(), set()
    partition_count = 0
    for angles in sorted(angular_families):
        assert lcm(*(a.denominator for a in angles)) == d//2
        residues = signed_residues(angles)
        accounted = set()
        for r in sorted(residues):
            part = interior_partition(r)
            if part is None:
                continue
            A, B, a, b = part
            reflected = tuple((1-x) % 2 for x in r)
            assert reflected in residues and interior_partition(reflected) is None
            assert r not in accounted and reflected not in accounted
            accounted.update((r, reflected))
            inner = set(interior_arcs(a, b))
            outer = set(exterior_arcs(r, A, B)) | set(exterior_arcs(reflected, A, B))
            assert len(inner) == 36 and len(outer) == 18
            assert not inner & inside and not outer & outside
            inside.update(inner)
            outside.update(outer)
            partition_count += 1
        assert accounted == residues
    for arcs in inside | outside:
        assert min(arcs) > 0 and sum(arcs) == 1
        assert lcm(*(a.denominator for a in arcs)) == d
    return partition_count, inside, outside


def compare_catalogue(d, side, expected, catalogue=CATALOGUE):
    actual = set()
    for row in read(catalogue / f"{side}-contributions.csv"):
        j, dim, divisor, w = (int(row[k]) for k in ("j", "dimension", "divisor", "weight"))
        if dim == 1:
            assert d not in (divisor, lcm(divisor, F(row["lower"]).denominator),
                             lcm(divisor, F(row["upper"]).denominator))
        if divisor != d:
            continue
        assert j == 3 and dim == 0 and w == 1
        base, dirs = affine_coordinates(row, 0)
        assert not dirs
        actual.add(tuple((*base, 1-sum(base))))
    assert actual == expected, (d, side, len(actual), len(expected))


def three_chord_points(side, d, catalogue=CATALOGUE):
    for row in read(catalogue / f"{side}-contributions.csv"):
        if int(row["divisor"]) == d and row["j"] == "3" and row["dimension"] == "0":
            assert row["weight"] == "1"
            base, _ = affine_coordinates(row, 0)
            yield tuple((*base, 1-sum(base)))


def reconstruct_exterior(d, catalogue=CATALOGUE):
    """For every high divisor, recover the fixed exterior triples from
    the interior triples using the two-cluster correspondence alone."""
    partitions = set()
    inside = set(three_chord_points("interior", d, catalogue))
    for g in inside:
        a = tuple(sum(g[::2])-2*x for x in g[::2])
        b = tuple(sum(g[1::2])-2*x for x in g[1::2])
        r = tuple(sorted(x % 2 for x in (*a, *(1+x for x in b))))
        assert len({unsigned(x-F(1, 2)) for x in r}) == 6
        partitions.add(r)

    reconstructed_inside, reconstructed_outside = set(), set()
    for r in partitions:
        A, B, a, b = interior_partition(r)
        inner = set(interior_arcs(a, b))
        reflected = tuple((1-x) % 2 for x in r)
        outer = set(exterior_arcs(r, A, B)) | set(exterior_arcs(reflected, A, B))
        assert len(inner) == 36 and len(outer) == 18
        assert not inner & reconstructed_inside and not outer & reconstructed_outside
        reconstructed_inside.update(inner)
        reconstructed_outside.update(outer)
    assert reconstructed_inside == inside
    assert reconstructed_outside == set(three_chord_points("exterior", d, catalogue))
    print(f"d={d}: {len(partitions)} partitions, all {len(reconstructed_outside)} exterior lists reconstructed")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--catalogue", type=Path, default=CATALOGUE)
    catalogue = parser.parse_args().catalogue
    for d, families in ((90, angle_families_90()), (210, angle_families_210())):
        count, inside, outside = construct(families, d)
        compare_catalogue(d, "interior", inside, catalogue)
        compare_catalogue(d, "exterior", outside, catalogue)
        print(f"d={d}: {len(families)} angular families; {count} signed partition pairs")
        print(f"  interior: {len(inside)} arc lists, {len(inside)//6}·n triples")
        print(f"  exterior: {len(outside)} arc lists, {len(outside)//2}·n triples")
        print(f"  intersection coefficients: {-len(inside)//3}, {-len(outside)}")
    for d in (42, 60, 84, 90, 120, 210):
        reconstruct_exterior(d, catalogue)


if __name__ == "__main__":
    main()
