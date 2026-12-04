"""The computer-assisted part of the proof of Theorem 1.1 of Paper I (Sections 4, 6 and 7).

    python3 proof/run.py          # Python standard library only

Steps (each prints the claim of CLAIMS.md it establishes):
  1. Table 1 of Poonen--Rubinstein: the 107 minimal relations of weight <= 12, by their construction.
  2. The 118 families of solutions of (2.6) (Theorem 4.6).
  3. The pieces for 3 lines (Section 6).
  4. The pieces for j = 4, ..., 8 lines (Lemma 6.3, Theorem 6.4); none for 8 lines.
  5. The quasi-polynomials L_j(n), compared with Theorem 7.3 (and zero for odd n), and X(n), x_k(n) from (3.2)
     and b_j = (n/2) L_j, compared with the formulas of Theorem 1.1 as polynomials on every even residue class
     modulo the common period.
"""
from __future__ import annotations

import os
import sys
import time
from collections import Counter
from fractions import Fraction as Fr
from math import comb, lcm

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", "verify"))

import formulas  # noqa: E402
from families import families  # noqa: E402
from pieces import check_M3, in_parallel, next_pieces, parallel_eq, pieces3  # noqa: E402
from polytopes import QP, intersect, nonempty_open, union_count  # noqa: E402
from relations import check_table1, minimal_relations  # noqa: E402

T0 = time.time()
failures = 0


def report(claim: str, ok: bool, msg: str) -> None:
    global failures
    print(f"[{'ok' if ok else 'FAIL'}] {claim}: {msg} ({time.time() - T0:.0f} s)", flush=True)
    failures += not ok


def L_qp(j: int, E: list) -> QP:
    """L_j(n): lattice points in the union of the open polytopes, minus those on H_j (l_1 parallel to l_2)."""
    d = 2 * j - 1
    U = union_count([e for e in E if len(e) < d], [tuple(r[-1] for r in e) for e in E if len(e) == d], d)
    EH = set()
    for e in E:
        f = intersect(e, parallel_eq(j), d)
        if f is not None and nonempty_open(f, d):
            EH.add(f)
    UH = union_count([e for e in EH if len(e) < d], [tuple(r[-1] for r in e) for e in EH if len(e) == d], d)
    return U + UH.scale(-1)


def main() -> None:
    T = minimal_relations()
    bad = check_table1(T)
    report("PR.6", not bad, f"{len(set().union(*T.values()))} minimal relations of weight <= 12, "
           "with the numbers of each type in Table 1 of Poonen--Rubinstein" + (f"; {bad}" if bad else ""))

    F = families()
    npar = Counter(len({b for b, c in f if b is not None}) for _, f in F)
    report("I.8", len(F) == 118 and npar == Counter({0: 89, 1: 24, 2: 4, 3: 1}),
           f"{len(F)} families of solutions of (2.6); by number of parameters {dict(sorted(npar.items()))}")

    report("I.5", check_M3(), "the matrix M3 agrees with the definition of m_r for all nested triples, n = 30")
    P3 = list(pieces3(F))
    dims = Counter(5 - len(E) for E in P3)
    report("I.5", dims == Counter({3: 1, 2: 15, 1: 285, 0: 2313}),
           f"open polytopes for 3 lines by dimension {dict(sorted(dims.items(), reverse=True))}")

    pieces = {3: P3}
    for j in range(4, 9):
        pieces[j] = next_pieces(pieces[j - 1], j, P3)
        dims = Counter(2 * j - 1 - len(E) for E in pieces[j])
        report("I.5", True, f"open polytopes for {j} lines by dimension {dict(sorted(dims.items(), reverse=True))}")
        if not pieces[j]:
            break
    report("I.5", not pieces.get(8, [1]), "no concurrent list of 8 lines: at most 7 lines meet outside the circle")

    Lq = {j: L_qp(j, E) for j, E in pieces.items() if E}
    report("I.6", True, "periods of L_j: " + ", ".join(f"L_{j}: {q.p}" for j, q in Lq.items()))
    P = lcm(2, *(q.p for q in Lq.values()))
    bad = [(j, r) for j, q in Lq.items() for r in range(0, P, 2)
           if any(q(n) != formulas.L(n, j) for n in (r + P * t for t in range(1, 5)))]
    report("I.11", not bad, f"L_j(n) agrees with Theorem 7.3 for j = 3..7 on all even residue classes mod {P}"
           + (f"; mismatches {bad[:5]}" if bad else ""))
    bad = [(j, r) for j, q in Lq.items() for r in range(1, P, 2) if any(q(r + P * t) for t in range(0, 4))]
    report("I.12", not bad, "L_j(n) = 0 for odd n: no three lines meet outside the circle for odd n"
           + (f"; nonzero {bad[:5]}" if bad else ""))

    def b(j, n):
        if j == 2:
            return 2 * comb(n, 4) - (n // 2) * (comb(n // 2 - 1, 2) + comb(n // 2, 2))
        return Fr(n, 2) * Lq[j](n) if j in Lq else 0

    J = max(Lq)
    # X(n) and x_k(n) are polynomials of degree <= 4 on each residue class; 6 values determine them.
    bad = [r for r in range(0, P, 2)
           if any(sum((-1) ** j * (j - 1) * b(j, n) for j in range(2, J + 1)) != formulas.X(n)
                  for n in (r + P * t for t in range(1, 7)))]
    report("I.6", not bad, f"X(n) agrees with Theorem 1.1 (2) on all {P // 2} even residue classes mod {P}"
           + (f"; mismatches {bad[:5]}" if bad else ""))
    bad = [(k, r) for r in range(0, P, 2) for k in range(3, 9)
           if any(sum((-1) ** (j - k) * comb(j, k) * b(j, n) for j in range(k, J + 1)) != formulas.x(n, k)
                  for n in (r + P * t for t in range(1, 6)))]
    report("I.6", not bad, f"x_k(n) agrees with Theorem 1.1 (3) for k = 3..8 on all even residue classes mod {P}"
           + (f"; mismatches {bad[:5]}" if bad else ""))
    sys.exit(1 if failures else 0)


if __name__ == "__main__":
    main()
