"""Exact sharpness examples for universal moment-simplex multiplicities.

The matrices are the Fourier transform over F_3 and its odd subspace
over F_3^2, with diagonal cubic phases. Use rational polynomials in a
cyclotomic field to verify their spectra, the cyclic frames, the common
moment vectors and total positive definiteness.
"""
from __future__ import annotations

from fractions import Fraction as F
from itertools import combinations, permutations
from math import gcd

from arrangement import cyclotomic


class Field:
    """Elements of Q(zeta_n), with exact coefficient vectors."""
    def __init__(self, n):
        self.n = n
        self.phi = cyclotomic(n)
        self.degree = len(self.phi) - 1
        self.zero = (F(0),) * self.degree
        self.one = self.scalar(1)
        self.powers = tuple(self.reduce([F(0)] * k + [F(1)]) for k in range(n))

    def scalar(self, value):
        return (F(value),) + (F(0),) * (self.degree - 1)

    def reduce(self, values):
        values = list(values)
        for i in range(len(values) - 1, self.degree - 1, -1):
            c = values[i]
            if c:
                for j, p in enumerate(self.phi):
                    values[i - self.degree + j] -= c * p
        return tuple(values[:self.degree] + [F(0)] * max(0, self.degree - len(values)))

    def add(self, *values):
        return tuple(sum(v) for v in zip(*values)) if values else self.zero

    def scale(self, x, value):
        return tuple(value * a for a in x)

    def mul(self, x, y):
        data = [F(0)] * (2 * self.degree - 1)
        for i, a in enumerate(x):
            if a:
                for j, b in enumerate(y):
                    if b:
                        data[i + j] += a * b
        return self.reduce(data)

    def root(self, angle):
        i = F(angle) * self.n
        assert i.denominator == 1
        return self.powers[int(i) % self.n]

    def embed(self, x, u):
        return self.add(*(self.scale(self.powers[i * u % self.n], v)
                          for i, v in enumerate(x) if v))

    def conj(self, x):
        return self.embed(x, -1)

    def dot(self, x, y):
        return self.add(*(self.mul(self.conj(a), b) for a, b in zip(x, y)))

    def mv(self, M, v):
        return tuple(self.add(*(self.mul(x, y) for x, y in zip(row, v))) for row in M)

    def mm(self, M, N):
        return tuple(tuple(self.add(*(self.mul(x, y) for x, y in zip(row, col)))
                           for col in zip(*N)) for row in M)

    def det(self, M):
        n = len(M)
        values = []
        for p in permutations(range(n)):
            sign = (-1) ** sum(p[i] > p[j] for i in range(n) for j in range(i + 1, n))
            v = self.scalar(sign)
            for i in range(n):
                v = self.mul(v, M[i][p[i]])
            values.append(v)
        return self.add(*values)

    def check_spectrum(self, A, angles):
        """The traces of powers 1..r determine the characteristic polynomial."""
        r = len(A)
        roots = [self.root(t) for t in angles]
        assert len(set(roots)) == r
        power = A
        for j in range(1, r + 1):
            trace = self.add(*(power[i][i] for i in range(r)))
            assert trace == self.add(*(self.root(j * t) for t in angles)), (j, angles)
            power = self.mm(power, A)


def diag(field, entries):
    return tuple(tuple(entries[i] if i == j else field.zero for j in range(len(entries)))
                 for i in range(len(entries)))


def check_example(field, A, h, x, spectra, moments):
    r = len(x)
    identity = diag(field, [field.one] * r)
    for M in (A, h):
        adjoint = tuple(tuple(field.conj(t) for t in row) for row in zip(*M))
        assert field.mm(adjoint, M) == identity
    assert field.mm(field.mm(h, h), h) == identity and h != identity

    frame = [x]
    for _ in range(r - 1):
        frame.append(field.mv(A, frame[-1]))
    assert field.det(tuple(zip(*frame))) != field.zero
    assert all(field.mv(h, v) == v for v in frame[:-1])
    norm = field.dot(x, x)
    assert norm[0] > 0 and not any(norm[1:])
    assert tuple(field.scale(field.dot(x, v), 1 / norm[0]) for v in frame[1:]) == moments

    power = identity
    for angles in spectra:
        field.check_spectrum(field.mm(A, power), angles)
        power = field.mm(power, h)

    # Sylvester's criterion for H and every conjugate. The leading principal
    # determinants in these examples are positive rationals.
    def entry(i, j):
        return field.one if i == j else (moments[j - i - 1] if i < j else
                                         field.conj(moments[i - j - 1]))

    H = tuple(tuple(entry(i, j) for j in range(r)) for i in range(r))
    minors = []
    for k in range(1, r + 1):
        minor = field.det(tuple(tuple(row[:k]) for row in H[:k]))
        assert minor[0] > 0 and not any(minor[1:]), minor
        minors.append(minor[0])

    # Independent combinatorial verification of all pairwise interlacing.
    sets = [tuple(int(t * field.n) for t in angles) for angles in spectra]
    for u in range(1, field.n):
        if gcd(u, field.n) != 1:
            continue
        for S, T in combinations(sets, 2):
            combined = sorted((u * x % field.n, label)
                              for label, U in enumerate((S, T)) for x in U)
            assert len({x for x, _ in combined}) == 2 * r
            assert all(combined[i][1] != combined[(i + 1) % (2 * r)][1]
                       for i in range(2 * r))
    assert gcd(r, *(i + 1 for i, z in enumerate(moments) if z != field.zero)) == 1
    print(f"rank {r}: three distinct spectra, cyclic frame, positive principal minors {minors}")


def rank3():
    f = Field(36)
    w = f.root(F(1, 3))
    inverse_sqrt3 = f.scale(f.add(f.root(F(1, 12)), f.root(F(-1, 12))), F(1, 3))
    A = tuple(tuple(f.mul(inverse_sqrt3, f.root(F(i * j, 3))) for j in range(3))
              for i in range(3))
    h = diag(f, (f.one, f.one, w))
    x = (f.scale(f.root(F(2, 3)), -1), f.one, f.zero)
    spectra = [(F(0), F(1, 4), F(1, 2)),
               (F(1, 36), F(13, 36), F(25, 36)),
               (F(1, 12), F(5, 12), F(11, 12))]
    moments = (f.scale(f.root(F(1, 12)), F(1, 2)), f.scalar(F(1, 2)))
    check_example(f, A, h, x, spectra, moments)


def rank4():
    f = Field(120)
    w = f.root(F(1, 3))
    kappa = f.scale(f.add(w, f.scale(f.root(F(2, 3)), -1)), F(1, 3))
    M = ((1, 0, 1, 1), (0, 1, 1, -1), (1, 1, -1, 0), (1, -1, 0, -1))
    fourier = tuple(tuple(f.scale(kappa, m) for m in row) for row in M)
    A = f.mm(fourier, diag(f, (f.one, f.one, w, f.one)))
    h = diag(f, (w, f.one, f.one, f.one))
    x = (f.zero, f.one, f.root(F(2, 3)), f.scalar(-1))
    spectra = [(F(0), F(1, 4), F(1, 3), F(3, 4)),
               (F(1, 24), F(7, 24), F(13, 24), F(19, 24)),
               (F(1, 10), F(3, 10), F(7, 10), F(9, 10))]
    moments = (kappa, f.scale(f.add(f.scalar(2), w), F(-1, 3)),
               f.mul(kappa, f.root(F(2, 3))))
    check_example(f, A, h, x, spectra, moments)


if __name__ == "__main__":
    rank3()
    rank4()
