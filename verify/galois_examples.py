"""Exact incidence and inside/outside checks for the examples of Paper II."""

from math import gcd
from itertools import combinations

from arrangement import concurrent, crosses

N = 30
SEVEN = [(1, 16), (0, 20), (23, 29), (25, 28), (2, 12), (3, 9), (4, 7)]


def image(lines, u, n):
    return {tuple(sorted((u * i % n, u * j % n))) for i, j in lines}


def signature(lines, n):
    """Return incidence multiplicity and each unit's interior/exterior status."""
    result = {}
    for u in range(1, n):
        if gcd(u, n) != 1:
            continue
        mapped = image(lines, u, n)
        l1, l2, *rest = sorted(mapped)
        assert (sum(l1) - sum(l2)) % n != 0
        assert len(set(l1 + l2)) == 4
        assert all(concurrent(l1, l2, l, n) for l in rest)
        # Inspect every other line to certify the exact multiplicity.
        full = {l1, l2}
        full.update(l for l in combinations(range(n), 2) if concurrent(l1, l2, l, n))
        assert full == mapped
        result[u] = "inside" if crosses(l1, l2) else "outside"
    return result


if __name__ == "__main__":
    data = signature(SEVEN, N)
    print("n=30, seven concurrent lines; Galois conjugates:")
    for u, kind in data.items():
        print(f"u={u:2d}: {kind}")
    assert sum(kind == "inside" for kind in data.values()) == 4
    assert all((kind == "inside") == (u % 5 in (2,3)) for u, kind in data.items())
