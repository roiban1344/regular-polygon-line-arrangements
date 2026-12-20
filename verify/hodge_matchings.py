#!/usr/bin/env python3
"""Exact checks and data for the Fermat-character matching identities (Paper VI)."""

import argparse
import csv
from collections import Counter
from itertools import combinations, combinations_with_replacement, permutations
from math import comb, factorial, gcd, prod
from pathlib import Path


def units(n):
    return [u for u in range(1, n) if gcd(u, n) == 1]


def hodge_levels(a, b):
    return [sum(x < y for x in a) - j for j, y in enumerate(sorted(b), 1)]


def profile(levels):
    low, high = min(levels), max(levels)
    counts = Counter(levels)
    return tuple(counts[k] for k in range(low, high + 1))


def character(a, b, pi, tau, n):
    forward = tuple((y - a[pi[j]]) % n for j, y in enumerate(b))
    backward = tuple((a[tau[j]] - y) % n for j, y in enumerate(b))
    return forward + backward


def age(c, n, u=1):
    residues = [(u * x) % n for x in c]
    assert all(residues) and sum(residues) % n == 0
    return sum(residues) // n


def hits(a, b, pi):
    return sum(a[pi[j]] < y for j, y in enumerate(b))


def check_pair(a, b, n, all_perms):
    r = len(a)
    tau = tuple(range(r))
    rho = hodge_levels(a, b)
    m_tau = hits(a, b, tau)
    ages = Counter()
    match_counts = []
    for pi in all_perms:
        m = hits(a, b, pi)
        k = age(character(a, b, pi, tau, n), n)
        assert k == r + m_tau - m
        ages[k] += 1
        match_counts.append(m)
    # Both sides are polynomials of degree r. Check at r+1 distinct integers.
    for x in range(r, 2 * r + 1):
        lhs = sum(count * comb(x + r - k, r) for k, count in ages.items())
        rhs = prod(x + level + 1 - m_tau for level in rho)
        assert lhs == rhs
    width = max(rho) - min(rho)
    assert max(match_counts) == r + min(rho)
    assert min(match_counts) == 1 + max(rho)
    # The signs of the eigenbasis of the invariant form alternate in the
    # circularly ordered union. Restrict to the B vertices and compare parity.
    signs = [j % 2 for j, x in enumerate(sorted(a + b)) if x in b]
    level_signs = [k % 2 for k in rho]
    assert sorted((signs.count(0), signs.count(1))) == sorted(
        (level_signs.count(0), level_signs.count(1))
    )
    if r <= 4:
        both_ages = [age(character(a, b, pi, tau, n), n)
                     for pi in all_perms for tau in all_perms]
        assert min(both_ages) == 1 + width
        assert max(both_ages) == 2 * r - 1 - width
        assert (all(k == r for k in both_ages)) == (width == r - 1)
    return width


def path_trace(r, span):
    """Trace of the 2r-th power of the path graph on span+1 vertices."""
    if span < 0:
        return 0
    total = 0
    for start in range(span + 1):
        row = [int(i == start) for i in range(span + 1)]
        for _ in range(2 * r):
            row = [(row[i - 1] if i else 0) + (row[i + 1] if i < span else 0)
                   for i in range(span + 1)]
        total += row[start]
    return total


def width_counts(r):
    traces = [path_trace(r, k) for k in range(r + 1)]
    return [traces[k] - 2 * traces[k - 1] + (traces[k - 2] if k >= 2 else 0)
            for k in range(1, r + 1)]


def nonzero_subsum(c, n):
    """True if the character has a proper nonempty zero subsum."""
    return any(sum(subset) % n == 0 for k in range(1, len(c))
               for subset in combinations(c, k))


def pairable(c, n):
    counts = Counter(c)
    return all(counts[x] == counts[n - x] for x in counts) and (
        n % 2 == 1 or counts[n // 2] % 2 == 0
    )


def ordered_multiplicity(c):
    return factorial(len(c)) // prod(factorial(k) for k in Counter(c).values())


def pairable_count(n, r):
    """Count characters admitting a partition into pairs of opposite residues."""
    # Multiply truncated exponential generating functions with integer
    # coefficients, scaled by factorial of the number of positions used.
    distribution = [1] + [0] * r
    for _ in range((n - 1) // 2):
        distribution = [sum(comb(2 * j, 2 * k) * comb(2 * k, k) * distribution[j - k]
                            for k in range(j + 1)) for j in range(r + 1)]
    if n % 2 == 0:
        distribution = [sum(comb(2 * j, 2 * k) * distribution[j - k]
                            for k in range(j + 1)) for j in range(r + 1)]
    return distribution[r]


def hodge_character_counts(n, r):
    """Count ordered Hodge characters via sorted tuples and multinomial weights."""
    us = units(n)
    total = standard = minimal = 0
    for prefix in combinations_with_replacement(range(1, n), 2 * r - 1):
        last = -sum(prefix) % n
        if last < prefix[-1]:
            continue
        c = prefix + (last,)
        if any(sum(u * x % n for x in c) != r * n for u in us):
            continue
        count = ordered_multiplicity(c)
        total += count
        if pairable(c, n):
            standard += count
        if not nonzero_subsum(c, n):
            minimal += count
    assert standard == pairable_count(n, r)
    return total, standard, minimal


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--widths-output', type=Path, required=True)
    parser.add_argument('--characters-output', type=Path, required=True)
    args = parser.parse_args()

    for r in range(2, 7):
        all_perms = list(permutations(range(r)))
        word_counts = Counter()
        for a in combinations(range(2 * r), r):
            b = tuple(x for x in range(2 * r) if x not in a)
            width = check_pair(a, b, 2 * r, all_perms)
            word_counts[width] += 1
        assert [word_counts[k] for k in range(r)] == width_counts(r)
        print(f'rank {r}: {sum(word_counts.values())} circular colour words verified', flush=True)

    for n, a, b, expected in [
        (7, (0, 1, 2), (3, 4, 5), [(1, 1, 1), (3,), (2, 1), (1, 2), (3,), (1, 1, 1)]),
        (12, (0, 1, 2), (4, 5, 7), [(1, 1, 1), (3,), (3,), (1, 1, 1)]),
        (36, (0, 9, 18), (1, 13, 25), [(3,)] * len(units(36))),
        (120, (0, 30, 40, 90), (5, 35, 65, 95), [(4,)] * len(units(120))),
    ]:
        actual = []
        all_perms = list(permutations(range(len(a))))
        for u in units(n):
            au, bu = tuple(u * x % n for x in a), tuple(u * x % n for x in b)
            check_pair(au, bu, n, all_perms)
            actual.append(profile(hodge_levels(au, bu)))
        assert actual == expected

    c = character((0, 1, 2), (4, 5, 7), (1, 2, 0), (0, 1, 2), 12)
    assert c == (3, 3, 7, 8, 8, 7)
    assert all(age(c, 12, u) == 3 for u in units(12))
    assert not nonzero_subsum(c, 12)
    # The same character in cyclic order reconstructs the six distinct vertices.
    steps = (7, 7, 3, 8, 3, 8)
    walk = [0]
    for step in steps:
        walk.append((walk[-1] + step) % 12)
    assert walk[-1] == 0 and set(walk[:-1:2]) == {0, 1, 2}
    assert set(walk[1:-1:2]) == {4, 5, 7}

    with args.widths_output.open('w', newline='') as f:
        writer = csv.writer(f, lineterminator='\n')
        writer.writerow(['rank', 'hodge_width', 'colour_words'])
        for r in range(2, 21):
            counts = width_counts(r)
            assert sum(counts) == comb(2 * r, r)
            assert counts[0] == 2 and counts[-1] == 2 * r
            assert sum(k * count for k, count in enumerate(counts)) == 4**r - 2 * comb(2 * r, r)
            for width, count in enumerate(counts):
                writer.writerow([r, width, count])

    coefficients = Path(__file__).resolve().parents[1] / 'data/totally-exterior-coefficients.csv'
    with coefficients.open() as f:
        b2 = [(int(row['divisor']), int(row['n_coefficient']), int(row['constant']))
              for row in csv.DictReader(f) if row['quantity'] == 'B2']
    with args.characters_output.open('w', newline='') as f:
        writer = csv.writer(f, lineterminator='\n')
        writer.writerow(['degree', 'rank', 'primitive_hodge_characters', 'pairable_characters',
                         'characters_without_proper_zero_subsum'])
        for r, degrees in [(2, range(2, 31)), (3, range(2, 31))]:
            for n in degrees:
                total, standard, minimal = hodge_character_counts(n, r)
                if r == 2:
                    assert standard == 3 * (n - 1) * (n - 2) + int(n % 2 == 0)
                    assert minimal == total - standard
                    assert minimal == 8 * sum(a * n + b for d, a, b in b2 if n % d == 0)
                else:
                    assert standard == 5 * (n - 1) * (3 * n * n - 15 * n + 20) + (
                        3 * (5 * n - 13) if n % 2 == 0 else 0)
                writer.writerow([n, r, total, standard, minimal])
                print(f'degree {n}, rank {r}: {total} Hodge characters', flush=True)


if __name__ == '__main__':
    main()
