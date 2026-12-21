"""Recover the maximal sevenfold chord configurations from Fu's Theorem 3.

Normalize the source tuple by a common torsion rotation, inversion and Galois
conjugation; then inspect all possible rotations/inversions of the target.
Verify the four resulting involutions by exact cyclotomic arithmetic and
produce the ten distinct primitive rotation classes (2 for 30, 8 for 60).
"""

import csv
from math import gcd
from pathlib import Path

import sympy as sp


EXAMPLES = (
    (30, (0, 1, 2, 3, 4, 5, 6, 9, 11, 14, 18, 22, 25, 27),
     (0, 2, 5, 9, 13, 16, 18, 21, 22, 23, 24, 25, 26, 27)),
    (60, (0, 1, 2, 4, 6, 8, 12, 22, 31, 40, 50, 54, 56, 58),
     (0, 9, 18, 28, 32, 34, 36, 38, 39, 40, 42, 44, 46, 50)),
)


def transform(chords, n, unit=1, shift=0):
    return tuple(sorted(tuple(sorted(((unit*a+shift) % n, (unit*b+shift) % n)))
                        for a, b in chords))


def normalize(chords, n):
    return min(transform(chords, n, shift=t) for t in range(n))


def mappings(n, source, target):
    for sign in (1, -1):
        for shift in source:
            image = tuple((sign*b+shift) % n for b in target)
            if set(source) != set(image):
                continue
            pairing = dict(zip(source, image))
            assert all(pairing[pairing[a]] == a for a in source)
            assert all(pairing[a] != a for a in source)
            yield sign, shift, tuple(sorted((a, b) for a, b in pairing.items() if a < b))


def verify_chords(n, chords, sign):
    x = sp.Symbol('x')
    phi = sp.Poly(sp.cyclotomic_poly(n, x), x, domain=sp.QQ)

    def root(k):
        return sp.Poly(x**(k % n), x, domain=sp.QQ).rem(phi)

    diameter, = [(a, b) for a, b in chords if (b-a) % n == n//2]
    t = diameter[0]
    a, b = next(chord for chord in chords if chord != diameter)
    numerator = root(a) + root(b)
    denominator = root(t) + root(a+b-t)
    radius = (numerator * sp.invert(denominator, phi)).rem(phi)
    for a, b in chords:
        assert ((root(t) + root(a+b-t)) * radius - root(a) - root(b)).rem(phi).is_zero
    squared = (radius * radius).rem(phi)
    coefficients = (1, -3, 1) if n == 30 else ((1, -7, 14, -8, 1) if sign == 1 else (1, -8, 14, -7, 1))
    value = sp.Poly(0, x, domain=sp.QQ)
    for coefficient in coefficients:
        value = (value * squared + coefficient).rem(phi)
    assert value.is_zero

    # At a finite nonvertex point all chord pairs have the same inside/outside status.
    a, b = chords[0]
    c, d = chords[1]
    return 'inside' if (a < c < b) != (a < d < b) else 'outside'


def rows():
    for n, source, target in EXAMPLES:
        base = list(mappings(n, source, target))
        assert len(base) == 2
        previous = set()
        for sign, shift, chords in base:
            verify_chords(n, chords, sign)
            orbit = {normalize(transform(chords, n, unit=u), n)
                     for u in range(1, n) if gcd(u, n) == 1}
            if orbit <= previous:
                continue
            assert not orbit & previous
            previous.update(orbit)
            positions = [verify_chords(n, representative, sign) for representative in sorted(orbit)]
            assert positions.count('inside') == positions.count('outside') == len(orbit)//2
            for representative, position in zip(sorted(orbit), positions):
                yield n, sign, shift, len(orbit), position, ' '.join(f'{a}-{b}' for a, b in representative)
        assert len(previous) == (2 if n == 30 else 8)


if __name__ == '__main__':
    data = list(rows())
    output = Path(__file__).resolve().parents[1] / 'data' / 'fu-sevenfold-orbits.csv'
    with output.open('w', newline='') as file:
        writer = csv.writer(file, lineterminator="\n")
        writer.writerow(('primitive_degree', 'target_sign', 'target_shift', 'galois_orbit_size', 'position', 'chords'))
        writer.writerows(data)
    print('Primitive rotation classes:', len(data))
