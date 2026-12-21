#!/usr/bin/env python3
"""Finite-field certificate for the chord-ratio theorem (Paper XI).

Conway–Jones plus the product-to-sum identity reduces every possible
nontrivial Galois coincidence of two unequal squared chord lengths to order
420. A homomorphism from the 420th cyclotomic integers into this finite field
separates all nonfixed length scaling factors. Uses only the Python stdlib.
"""
from math import gcd, isqrt

N = 420
P = 1000002361
ROOT = 132031079


def verify():
    assert P % N == 1 and P > 1
    assert all(P % d for d in range(2, isqrt(P) + 1))
    assert pow(ROOT, N, P) == 1
    assert all(pow(ROOT, N // q, P) != 1 for q in (2, 3, 5, 7))
    chord_squares = [(2 - pow(ROOT, k, P) - pow(ROOT, (-k) % N, P)) % P for k in range(N)]
    assert all(chord_squares[k] != 0 for k in range(1, N))
    inverse = [0] + [pow(x, P - 2, P) for x in chord_squares[1:]]
    checked = 0
    for u in range(1, N // 2):
        if gcd(u, N) != 1:
            continue
        seen = {}
        for k in range(1, N // 2 + 1):
            image = u*k % N
            # These lengths are already fixed before reducing to F_P.
            if image in (k, (-k) % N):
                continue
            scaling = chord_squares[image] * inverse[k] % P
            assert scaling not in seen, (u, k, seen.get(scaling))
            seen[scaling] = k
            checked += 1
    assert checked == 8976
    return checked


if __name__ == '__main__':
    print(f'Both the field and its primitive 420th root were verified; all {verify()} nonfixed scaling factors are distinct for their respective automorphisms.')
