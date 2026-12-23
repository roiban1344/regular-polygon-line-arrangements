"""Picard ranks of prime-degree Fermat surfaces from multiplicative-subgroup energy.

Exact verification against the four-arc calculation, and finite exceptional
primes where complex f-th roots cease to have distinct unordered pair sums.
The prime-power lifting criterion is checked independently against winding
averages for degrees 9, 25, 27, 49 and 81.
"""

import csv
from collections import Counter
from itertools import combinations_with_replacement
from math import gcd
from pathlib import Path
import runpy

import sympy as sp


ROOT = Path(__file__).resolve().parents[1]
ARC = runpy.run_path(str(ROOT / 'experiments' / '2026-12-20-fermat-newton-chords.py'))


def subgroup(l, f):
    assert (l-1) % f == 0
    return {pow(a, (l-1)//f, l) for a in range(1, l)}


def energy(l, f):
    h = subgroup(l, f)
    assert len(h) == f
    counts = Counter((a+b) % l for a in h for b in h)
    total = sum(v*v for v in counts.values())
    assert total % f == 0
    return total//f


def picard(l, f):
    if not f % 2:
        return l**3 - 4*l*l + 6*l - 2
    t = energy(l, f)
    return 1 + 3*(l-1)*(l-1 + (f-1)**2 - t)


def bad_primes(f):
    """All split primes where two unordered root pairs have an equal sum."""
    x = sp.Symbol('x')
    phi = sp.Poly(sp.cyclotomic_poly(f, x), x, domain=sp.ZZ)
    roots = [sp.Poly(x**i, x, domain=sp.ZZ).rem(phi) for i in range(f)]
    seen = set()
    exceptional = set()
    for a in range(f):
        for b, c in combinations_with_replacement(range(f), 2):
            if (b, c) == (0, a):
                continue
            poly = roots[0] + roots[a] - roots[b] - roots[c]
            assert not poly.is_zero
            key = tuple(poly.all_coeffs())
            if key in seen:
                continue
            seen.add(key)
            norm = abs(int(phi.resultant(poly)))
            assert norm > 0
            exceptional.update(l for l in sp.factorint(norm) if l % f == 1)
    return sorted(exceptional)


def valuation_l(x, l):
    exponent = 0
    while x % l == 0:
        x //= l
        exponent += 1
    return exponent


def prime_power_picard(l, a, group):
    """All odd prime powers; group is a subgroup of U(l**a)."""
    n = l**a
    if len(group) % 2 == 0:
        return n**3 - 4*n*n + 6*n - 2
    levels = {}
    result = 1
    for k in range(1, a+1):
        m = l**k
        h = {u % m for u in group}
        size = (l-1)*l**(k-1)
        valuation = Counter(valuation_l(u-1, l) for u in h if u != 1)
        sums = Counter((u+v) % m for u in h for v in h)
        t, rem = divmod(sum(v*v for v in sums.values()), len(h))
        assert rem == 0
        layers = sum(l**e * count**2 for e, count in valuation.items())
        result += 3*size*(size + layers - t)
        levels[k] = size, valuation
        for j in range(1, k):
            lower_size, lower_valuation = levels[j]
            pairs = sum(l**(k-j+e) * count * valuation[k-j+e]
                        for e, count in lower_valuation.items())
            result += 6*lower_size*(size + pairs)
    if l == 3:
        c = a - valuation_l(len(group), l)
        for k in range(2, a+1):
            choices = 3**(2*(k-c)) if k > c else 6
            result += 4*2*3**(k-2)*choices
    return result


def verify_power(n):
    cases = 0
    types = list(ARC['index_types'](n))
    for group, generators, cosets in ARC['subgroups'](n):
        unit_coset = {u: min(u*v % n for v in group) for u in range(1, n) if gcd(u, n) == 1}
        # Precompute the lifted distributions and the winding of each residue.
        lifted = {}
        for b in range(1, n):
            d = gcd(b, n)
            m = n//d
            lifted[b] = Counter(unit_coset[b//d + j*m] for j in range(d))
        pure = 1
        for index, multiplicity, _ in types:
            counts = Counter()
            for b in index:
                counts.update(lifted[b])
            balanced = all(counts[c] == counts[unit_coset[-c % n]] for c in counts)
            reference = all(sum(ARC['winding'](index, u, n) for u in coset) == 0 for coset in cosets)
            assert balanced == reference, (n, group, index)
            if balanced:
                pure += multiplicity
        l = int(next(iter(sp.factorint(n))))
        a = valuation_l(n, l)
        assert pure == prime_power_picard(l, a, group), (n, group, pure)
        if sp.isprime(sp.integer_nthroot(n, 2)[0]) and sp.integer_nthroot(n, 2)[1]:
            l = int(sp.integer_nthroot(n, 2)[0])
            if len(group) % l == 0 and len(group) % 2 == 1:
                d = len(group)//l
                formula = 1 + (l**3+1)*(picard(l, d)-1) + 6*l*(l-1)**2*d
                if l == 3:
                    formula += 72
                assert pure == formula, (n, group, pure, formula)
        cases += 1
    return cases


def verify_against_arcs():
    with (ROOT/'data'/'fermat-newton-chord-counts.csv').open() as file:
        for row in csv.DictReader(file):
            l = int(row['degree'])
            f = int(row['frobenius_order'])
            if sp.isprime(l):
                assert picard(l, f) == int(row['pure']), row


if __name__ == '__main__':
    verify_against_arcs()
    with (ROOT/'data'/'prime-fermat-energy.csv').open('w', newline='') as file:
        writer = csv.writer(file)
        writer.writerow(('degree', 'frobenius_order', 'energy_over_order', 'picard', 'jump'))
        for l in map(int, sp.primerange(5, 1000)):
            for f in sp.divisors(l-1):
                if f % 2 == 0:
                    continue
                t = energy(l, f)
                rho = picard(l, f)
                jump = rho-picard(l, 1)
                assert (jump == 0) == (f in (1, 3))
                writer.writerow((l, f, t, rho, jump))
    with (ROOT/'data'/'fermat-energy-exceptional-primes.csv').open('w', newline='') as file:
        writer = csv.writer(file)
        writer.writerow(('frobenius_order', 'degree', 'energy_over_order', 'picard'))
        for f in range(3, 16, 2):
            exceptional = bad_primes(f)
            print(f, exceptional, flush=True)
            for l in exceptional:
                t = energy(l, f)
                assert t > 2*f-1
                writer.writerow((f, l, t, picard(l, f)))
    print('Prime-power checks:', [(n, verify_power(n)) for n in (9, 25, 27, 49, 81)])
    with (ROOT/'data'/'fermat-prime-power-picard.csv').open('w', newline='') as file:
        writer = csv.writer(file)
        writer.writerow(('degree', 'p_residues', 'frobenius_order', 'picard'))
        for n in (9, 25, 27, 49, 81, 121, 125, 243, 343):
            l = int(next(iter(sp.factorint(n))))
            a = valuation_l(n, l)
            for group, generators, _ in ARC['subgroups'](n):
                writer.writerow((n, ';'.join(map(str, generators)), len(group), prime_power_picard(l, a, group)))
