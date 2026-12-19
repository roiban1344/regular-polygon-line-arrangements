"""Primitive totally crossing four-vertex types with Galois orbit size <= 2.

The search is exhaustive for these orbit sizes by the bound phi(d) <= 96.
Only integer arithmetic is used; NumPy batches the enumeration.
"""

from __future__ import annotations

import argparse
import csv
from math import gcd
from pathlib import Path

import numpy as np


def totients(limit):
    phi = list(range(limit + 1))
    for p in range(2, limit + 1):
        if phi[p] == p:
            for k in range(p, limit + 1, p):
                phi[k] -= phi[k] // p
    return phi


def arc_code(points, d):
    """Encode the least cyclic rotation/reversal of the four arc lengths."""
    arcs = np.column_stack((np.diff(points, axis=1), d - points[:, 3] + points[:, 0]))
    candidates = []
    for a in (arcs, arcs[:, ::-1]):
        for r in range(4):
            b = np.roll(a, r, axis=1)
            candidates.append(((b[:, 0] * d + b[:, 1]) * d + b[:, 2]) * d + b[:, 3])
    return np.minimum.reduce(candidates)


def image_code(points, u, d):
    return arc_code(np.sort(points * u % d, axis=1), d)


def decode(code, d):
    arcs = []
    for _ in range(4):
        code, rem = divmod(int(code), d)
        arcs.append(rem)
    return tuple(reversed(arcs))


def totally_crossing(points, units, d):
    a, b, c, e = points
    for u in units:
        lo, hi = sorted((a * u % d, c * u % d))
        if (lo < b * u % d < hi) == (lo < e * u % d < hi):
            return False
    return True


def is_kite(arcs):
    a, b, c, e = arcs
    return (a == b and c == e) or (b == c and a == e)


def classify(d):
    units = [u for u in range(1, d) if gcd(u, d) == 1]
    squares = sorted({u * u % d for u in units} - {1})
    result = {}
    # At least one arc is minimal. Rotate so this arc is the first.
    for a in range(1, d // 4 + 1):
        arc_range = np.arange(a, d - 2 * a + 1)
        b, c = np.meshgrid(arc_range, arc_range, indexing="ij")
        e = d - a - b - c
        primitive = np.gcd(np.gcd(np.gcd(a, b), c), e) == 1
        mask = (e >= a) & primitive
        b, c = b[mask], c[mask]
        points = np.column_stack((np.zeros_like(b), np.full_like(b, a), a + b, a + b + c))
        if not len(points):
            continue
        base = arc_code(points, d)
        # The Galois action on an orbit of length at most two factors through C2.
        for u in squares:
            keep = image_code(points, u, d) == base
            points, base = points[keep], base[keep]
            if not len(points):
                break
        for point, key in zip(points, base):
            key = int(key)
            if key in result:
                continue
            vertices = tuple(map(int, point))
            images = {u: int(image_code(point[None, :], u, d)[0]) for u in units}
            orbit_size = len(set(images.values()))
            if orbit_size > 2 or not totally_crossing(vertices, units, d):
                continue
            arcs = decode(key, d)
            if arcs[0] == arcs[2] and arcs[1] == arcs[3]:
                continue  # two diameters meet at the centre
            kite = is_kite(arcs)
            if orbit_size == 2 and not kite:
                assert d % 5 == 0, (d, arcs)
                assert all((images[u] == key) == (u % 5 in (1, 4)) for u in units)
            result[key] = (d, *arcs, orbit_size, "kite" if kite else "sporadic")
    return sorted(result.values())


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    default_path = Path(__file__).resolve().parents[1] / "data" / "galois-types.csv"
    parser.add_argument("--output", type=Path, default=default_path)
    args = parser.parse_args()
    # phi(d) >= sqrt(d/2), so phi(d) <= 96 implies d <= 2*96**2.
    phi = totients(2 * 96**2)
    denominators = [d for d in range(4, len(phi)) if phi[d] <= 96]
    assert max(denominators) == 420
    rows = []
    for d in denominators:
        found = classify(d)
        if found:
            print(f"d={d}: {len(found)} types", flush=True)
            rows.extend(found)
    assert sum(r[-1] == "kite" for r in rows) == 11
    assert sum(r[-2:] == (1, "sporadic") for r in rows) == 10
    assert sum(r[-2:] == (2, "sporadic") for r in rows) == 20
    with args.output.open("w", encoding="utf-8", newline="") as stream:
        writer = csv.writer(stream, lineterminator="\n")
        writer.writerow(("d", "g1", "g2", "g3", "g4", "orbit_size", "kind"))
        writer.writerows(rows)
    print(f"{len(rows)} types verified", flush=True)


if __name__ == "__main__":
    main()
