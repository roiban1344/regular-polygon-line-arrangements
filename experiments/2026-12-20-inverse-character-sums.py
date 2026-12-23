"""Exact inverse test (Paper XII) for Gauss and Jacobi sums of odd field degree.

Gauss: all character orders m <= 2000, p in {2,3,5,7}, with odd
ord_m(p). All passing profiles are listed at the least admissible field degree. Jacobi: all pairs of
characters of joint order m <= 120 for p in {2,7}, modulo simultaneous
Galois action and interchange. No enumeration of the field is necessary.
"""

import csv
from math import gcd
from pathlib import Path


DATA = Path(__file__).resolve().parents[1] / "data"


def order(p, m):
    x, f = p % m, 1
    while x != 1:
        x = p * x % m
        f += 1
    return f


def residue_sums(p, m, f):
    """Return m times Stickelberger's Gauss valuation for every exponent."""
    sums = [None] * m
    sums[0] = 0
    for start in range(1, m):
        if sums[start] is not None:
            continue
        cycle = [start]
        x = p * start % m
        while x != start:
            cycle.append(x)
            x = p * x % m
        assert f % len(cycle) == 0
        total = sum(cycle) * (f // len(cycle))
        for x in cycle:
            sums[x] = total
    return sums


# Values +1 on the quadratic residues of the indicated primitive character.
PROFILES = {2: (7, {1, 2, 4}, 2, 1),
            5: (4, {1}, 4, 1),
            7: (3, {1}, 2, 3)}


def sign(u, modulus, positive):
    return 1 if u % modulus in positive else -1


def gauss_rows(bound):
    for p in (2, 3, 5, 7):
        for m in range(2, bound + 1):
            if gcd(p, m) != 1:
                continue
            f = order(p, m)
            if f % 2 == 0:
                continue
            units = [u for u in range(1, m) if gcd(u, m) == 1]
            sums = residue_sums(p, m, f)
            if all(2 * sums[u] == f * m for u in units):
                if p == 3:
                    yield p, m, f, f, "flat"
                continue
            if p not in PROFILES:
                continue
            d, positive, denominator, s = PROFILES[p]
            if m % d:
                continue
            differences = [denominator * s * (2 * sums[u] - f * m)
                           * sign(u, d, positive) for u in units]
            if all(x == differences[0] for x in differences) and abs(differences[0]) == 2 * m:
                yield p, m, f, s * f, f"D=-{d}"


def jacobi_rows(bound):
    for p in (2, 7):
        d, positive, _, _ = PROFILES[p]
        for m in range(d, bound + 1, d):
            if gcd(p, m) != 1:
                continue
            f = order(p, m)
            if f % 2 == 0:
                continue
            units = [u for u in range(1, m) if gcd(u, m) == 1]
            sums = residue_sums(p, m, f)
            visited = set()
            for a in range(1, m):
                for b in range(a, m):
                    if (a + b) % m == 0 or gcd(gcd(a, b), m) != 1:
                        continue
                    if (a, b) in visited:
                        continue
                    for u in units:
                        visited.add(tuple(sorted((u * a % m, u * b % m))))
                    first = 2 * (sums[a] + sums[b] - sums[(a + b) % m]) - f * m
                    if abs(first) != m:
                        continue
                    if all(2 * (sums[u * a % m] + sums[u * b % m] - sums[u * (a + b) % m])
                           - f * m == first * sign(u, d, positive) for u in units):
                        yield p, m, f, a, b, f"D=-{d}"


def write_csv(name, header, rows):
    rows = list(rows)
    with (DATA / name).open("w", newline="") as file:
        writer = csv.writer(file)
        writer.writerow(header)
        writer.writerows(rows)
    return rows


def verify_families():
    for p, base, d, positive, denominator, s in (
        (2, 7, 7, {1, 2, 4}, 2, 1),
        (7, 3, 3, {1}, 2, 3),
    ):
        for exponent in range(1, 6):
            m = base ** exponent
            f = order(p, m)
            sums = residue_sums(p, m, f)
            # Both Gauss and equal-character Jacobi sums, at their respective field degrees.
            for u in range(1, m):
                if gcd(u, m) == 1:
                    chi = sign(u, d, positive)
                    assert denominator * s * (2 * sums[u] - f * m) == -2 * m * chi
                    assert 2 * (2 * sums[u] - sums[2*u % m]) - f * m == -m * chi


if __name__ == "__main__":
    verify_families()
    gauss = write_csv("inverse-gauss-orders.csv", ("p", "m", "order_p", "field_degree", "profile"), gauss_rows(2000))
    jacobi = write_csv("inverse-jacobi-characters.csv", ("p", "m", "field_degree", "a", "b", "profile"), jacobi_rows(120))
    print("Gauss (nonflat):", [row for row in gauss if row[-1] != "flat"])
    print("Gauss (flat):", [row for row in gauss if row[-1] == "flat"])
    print("Jacobi:", len(jacobi), "orbits", sorted({(p, m, f) for p, m, f, *_ in jacobi}))
