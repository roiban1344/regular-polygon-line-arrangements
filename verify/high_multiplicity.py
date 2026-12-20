"""Certificates of the Galois/rotation orbits of six- and seven-fold points.

Paper I's multiplicity bounds and counts extend these finite certificates
at n=30 and n=60 to all n; see Paper II.
"""
from __future__ import annotations

import argparse
import csv
from math import gcd
from pathlib import Path

from arrangement import crosses
from totally_interior import act, all_lines, rotation_class

ROOT = Path(__file__).resolve().parents[1]

# Exterior representatives modulo rotation. The exact test below certifies
# their full incidence sets; Paper I's counts certify completeness.
SEEDS = {
    (30, 6): [
        ((0, 1), (2, 28), (3, 23), (4, 14), (5, 9), (6, 7)),
        ((0, 1), (3, 26), (4, 22), (5, 17), (6, 13), (8, 9)),
        ((0, 1), (3, 27), (5, 22), (6, 19), (8, 14), (10, 11)),
        ((0, 2), (4, 27), (5, 25), (8, 18), (9, 16), (11, 13)),
    ],
    (30, 7): [
        ((0, 3), (4, 28), (5, 25), (6, 21), (7, 17), (8, 14), (9, 12)),
    ],
    (60, 7): [
        ((0, 2), (4, 56), (6, 46), (7, 37), (8, 28), (10, 18), (12, 14)),
        ((0, 2), (6, 52), (8, 44), (9, 39), (10, 34), (12, 26), (16, 18)),
        ((0, 2), (6, 54), (10, 44), (11, 41), (12, 38), (16, 28), (20, 22)),
        ((0, 4), (8, 54), (10, 50), (13, 43), (16, 36), (18, 32), (22, 26)),
        ((0, 6), (8, 56), (10, 50), (12, 42), (14, 34), (16, 28), (18, 24)),
    ],
}


def position(lines):
    return "I" if crosses(*lines[:2]) else "X"


def class_image(lines, u, d):
    return rotation_class(act(lines, u, d), d)


def flipping_units(orb, units, d):
    return [u for u in units if all(position(class_image(S, u, d)) != position(S)
                                    for S in orb)]


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--output", type=Path,
                        default=ROOT / "data" / "high-multiplicity-orbits.csv")
    args = parser.parse_args()
    rows = []
    for (d, k), seeds in SEEDS.items():
        units = [u for u in range(1, d) if gcd(u, d) == 1]
        exterior = set(seeds)
        for S in exterior:
            assert rotation_class(S, d) == S
            assert all_lines(S[:2], d) == S
            assert position(S) == "X" and len(S) == k
        expected = 4 if (d, k) == (30, 6) else (1 if d == 30 else 5)
        assert len(exterior) == expected
        remaining = {class_image(S, u, d) for S in exterior for u in units}
        classes = set(remaining)
        assert {S for S in classes if position(S) == "X"} == exterior
        assert len(classes) == 2 * expected
        index = 0
        total_flips = flipping_units(classes, units, d)
        print(f"d={d}, k={k}: {len(classes)} rotation classes; global flipping units {total_flips}")
        while remaining:
            S = min(remaining & exterior)
            orbit = {class_image(S, u, d) for u in units}
            remaining -= orbit
            index += 1
            n_inside = sum(position(R) == "I" for R in orbit)
            n_outside = sum(position(R) == "X" for R in orbit)
            assert n_inside == n_outside
            flips = flipping_units(orbit, units, d)
            assert flips
            print(f"  orbit {index}: {n_inside} inside + {n_outside} outside; flipping units {flips}")
            for R in sorted(orbit):
                assert all_lines(R[:2], d) == R and len(R) == k
                rows.append((d, k, index, position(R),
                             " ".join(map(str, flips)),
                             " ".join(f"{i}-{j}" for i, j in R)))
        assert total_flips == ({
            (30, 6): [11, 19],
            (30, 7): [7, 13, 17, 23],
            (60, 7): [],
        }[(d, k)])

    with args.output.open("w", encoding="utf-8", newline="") as stream:
        writer = csv.writer(stream, lineterminator="\n")
        writer.writerow(("d", "multiplicity", "galois_orbit", "position",
                         "orbit_flipping_units", "incident_lines"))
        writer.writerows(rows)


if __name__ == "__main__":
    main()
