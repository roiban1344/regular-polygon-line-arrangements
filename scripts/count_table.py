"""Generate the public count table from the closed formulas (Python standard library)."""

from __future__ import annotations

import argparse
import csv
from math import comb
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "verify"))
import formulas


def row(n: int) -> dict[str, int]:
    """All counts for n >= 3, including the odd case of Paper I, Proposition 3.5."""
    if n < 3:
        raise ValueError("n must be at least 3")
    if n % 2:
        interior = comb(n, 4)
        exterior = n * (n - 1) * (n - 3) * (2 * n - 7) // 24
        vertices = n + interior + exterior
        edges = n * (n - 1) * (n * n - 6 * n + 11) // 4
        regions = edges - vertices + 1
        multiplicities = {k: exterior if k == 2 else 0 for k in range(2, 8)}
        pairs = exterior
    else:
        vertices, exterior = formulas.V(n), formulas.X(n)
        edges, regions = formulas.E(n), formulas.Fr(n)
        interior = vertices - n - exterior
        multiplicities = {k: formulas.x(n, k) for k in range(2, 8)}
        pairs = n * (n - 2) * (n - 4) * (2 * n - 3) // 24
    values = dict(n=n, V=vertices, I=interior, X=exterior, E=edges, F=regions, b2=pairs)
    values.update({f"x{k}": v for k, v in multiplicities.items()})
    assert all(v == int(v) and v >= 0 for v in values.values()), values
    assert vertices == n + interior + exterior
    assert edges == vertices + regions - 1
    assert sum(multiplicities.values()) == exterior
    assert sum(comb(k, 2) * v for k, v in multiplicities.items()) == pairs
    return {key: int(v) for key, v in values.items()}


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--max-n", type=int, default=2520)
    parser.add_argument("--output", type=Path, default=ROOT / "data" / "counts.csv")
    args = parser.parse_args()
    if args.max_n < 3:
        parser.error("--max-n must be at least 3")
    first = row(3)
    with args.output.open("w", encoding="utf-8", newline="") as stream:
        writer = csv.DictWriter(stream, fieldnames=list(first), lineterminator="\n")
        writer.writeheader()
        writer.writerows(row(n) for n in range(3, args.max_n + 1))


if __name__ == "__main__":
    main()
