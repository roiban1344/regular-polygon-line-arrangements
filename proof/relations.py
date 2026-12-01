"""The minimal vanishing sums of roots of unity of weight at most 12 (Poonen--Rubinstein, Table 1).

A root of unity zeta_N^e with N = 2 * 3 * 5 * 7 * 11 = 2310 is stored as its exponent e in Z/N. Every minimal
relation of weight at most 12 involves only N-th roots of unity after a rotation (Paper I, Section 4; this is
Lemma 1 of Poonen--Rubinstein, from Mann's theorem). A relation is stored as the sorted tuple of exponents, and
relations that differ by a rotation (multiplication by a root of unity) are identified by `canon`.

R_p is 1 + zeta_p + ... + zeta_p^(p-1). The relation (S : T_1, ..., T_j) is obtained by rotating each T_i so
that it shares exactly one root with S (a different root for each i), subtracting the T_i from S and absorbing
the minus signs into the roots (-1 = zeta_N^(N/2)). Theorem 3 of Poonen--Rubinstein states that the relations
built below are all minimal relations of weight at most 12; `check_table1` compares the numbers of each type
with their Table 1.
"""
from __future__ import annotations

import cmath
from itertools import combinations, permutations, product

N = 2310
HALF = N // 2  # -1 = zeta_N^HALF


def R(p: int) -> tuple[int, ...]:
    return tuple(sorted((N // p) * k for k in range(p)))


def canon(rel) -> tuple[int, ...]:
    """Representative up to rotation: rotate each root to 1 and take the smallest sorted tuple."""
    rel = list(rel)
    return min(tuple(sorted((e - a) % N for e in rel)) for a in set(rel))


def rotate(rel, r: int) -> tuple[int, ...]:
    return tuple(sorted((e + r) % N for e in rel))


def subtract(S, Ts) -> set[tuple[int, ...]]:
    """All relations (S : T_1, ..., T_j), up to rotation."""
    out = set()
    S = tuple(S)
    for chosen in combinations(range(len(S)), len(Ts)):
        for perm in set(permutations(chosen)):
            choices = []
            for Ti, si in zip(Ts, perm):
                opts = []
                for t in set(Ti):
                    rr = rotate(Ti, (S[si] - t) % N)
                    if len(set(rr) & set(S)) == 1:
                        opts.append(rr)
                choices.append(opts)
            for pick in product(*choices):
                rest = [S[k] for k in range(len(S)) if k not in perm]
                for si, rr in zip(perm, pick):
                    rest += [(e + HALF) % N for e in rr if e != S[si]]
                out.add(canon(rest))
    return out


def minimal_relations() -> dict[str, set[tuple[int, ...]]]:
    """{type: set of relations up to rotation}, in the notation of Poonen--Rubinstein's Table 1."""
    R2, R3, R5, R7, R11 = R(2), R(3), R(5), R(7), R(11)
    T = {"R2": {canon(R2)}, "R3": {canon(R3)}, "R5": {canon(R5)}, "R7": {canon(R7)}, "R11": {canon(R11)}}
    for k in range(1, 5):
        T[f"(R5:{k}R3)"] = subtract(R5, [R3] * k)
    for k in range(1, 6):
        T[f"(R7:{k}R3)"] = subtract(R7, [R3] * k)
    T["(R7:R5)"] = subtract(R7, [R5])
    T["(R7:R5,R3)"] = subtract(R7, [R5, R3])
    T["(R7:R5,2R3)"] = subtract(R7, [R5, R3, R3])
    T["(R7:(R5:R3))"] = set().union(*(subtract(R7, [x]) for x in T["(R5:1R3)"]))
    T["(R7:(R5:R3),R3)"] = set().union(*(subtract(R7, [x, R3]) for x in T["(R5:1R3)"]))
    T["(R7:(R5:2R3))"] = set().union(*(subtract(R7, [x]) for x in T["(R5:2R3)"]))
    T["(R11:R3)"] = subtract(R11, [R3])
    return T


# The number of relations of each type in Table 1 of Poonen--Rubinstein.
TABLE1 = {"R2": 1, "R3": 1, "R5": 1, "(R5:1R3)": 1, "(R5:2R3)": 2, "R7": 1, "(R5:3R3)": 2, "(R7:1R3)": 1,
          "(R5:4R3)": 1, "(R7:2R3)": 3, "(R7:3R3)": 5, "(R7:R5)": 1, "(R7:4R3)": 5, "(R7:R5,R3)": 6,
          "(R7:(R5:R3))": 6, "R11": 1, "(R7:5R3)": 3, "(R7:R5,2R3)": 15, "(R7:(R5:R3),R3)": 36,
          "(R7:(R5:2R3))": 14, "(R11:R3)": 1}


def check_table1(T) -> list[str]:
    """Differences from Table 1 (empty if none). Also checks numerically that each relation vanishes."""
    bad = [k for k in TABLE1 if len(T.get(k, ())) != TABLE1[k]]
    for k, rels in T.items():
        for r in rels:
            if abs(sum(cmath.exp(2j * cmath.pi * e / N) for e in r)) > 1e-9:
                bad.append(f"{k} does not vanish")
    if len(set().union(*T.values())) != 107:
        bad.append("not 107 distinct relations")
    return bad
