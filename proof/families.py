"""The solutions of  sum_{r=1}^{6} cos(pi alpha_r) = 0  (Paper I, equation (2.4)), as finitely many families.

The twelve roots exp(+-i pi alpha_r) form a relation of weight 12 that is stable under complex conjugation.
By Lemma 4 of Poonen--Rubinstein it decomposes into minimal relations, each of which is either
  (a) stable under conjugation itself: S = e(r) S_0 with S_0 from Table 1 and e(x) = exp(2 pi i x). Then
      conj(S) = S forces r into a finite set. Each pair of non-real roots e(beta), e(-beta) gives one
      alpha = 2 beta. A real root (beta = 0 or 1/2) is half of a pair: the real roots of all blocks together must
      come in equal pairs, which give alpha = 0 (two roots 1) or alpha = 1 (two roots -1); or
  (b) one of a pair (T, conj(T)) with T = e(y) T_0, where the rotation y is free. Each root e(e/N) of T_0
      gives alpha = Y + 2e/N with the free parameter Y = 2y.
The weights satisfy sum w(S) + 2 sum w(T) = 12.

A family is a tuple of six linear forms alpha_r = Y_b + c (b the index of a free parameter) or alpha_r = c
(b = None). Since cos is even and 2-periodic, alpha is taken up to sign and up to multiples of 2.
"""
from __future__ import annotations

from collections import Counter, defaultdict
from fractions import Fraction as Fr
from itertools import combinations_with_replacement, product

from relations import N, minimal_relations


def mod1(q: Fr) -> Fr:
    return q - (q.numerator // q.denominator)


def mod2(q: Fr) -> Fr:
    return q - 2 * (q.numerator // (2 * q.denominator))


def norm_alpha(a: Fr) -> Fr:
    """Representative of alpha up to sign and 2Z, in [0, 1]."""
    a = mod2(a)
    return 2 - a if a > 1 else a


def all_relations():
    return [(typ, r) for typ, rels in minimal_relations().items() for r in sorted(rels)]


def self_conjugate_blocks(rels):
    """(type, weight, alphas of the non-real pairs, Counter of real roots {+1: count, -1: count})."""
    out = {}
    for typ, S0 in rels:
        for c in range(N):
            # conj(e(r) S_0) = e(r) S_0 with 2rN = c (mod N)
            if Counter((-e) % N for e in S0) != Counter((e + c) % N for e in S0):
                continue
            for r in (Fr(c, 2 * N), Fr(c, 2 * N) + Fr(1, 2)):
                betas = tuple(sorted(mod1(r + Fr(e, N)) for e in S0))
                if betas in out:
                    continue
                alphas, real = [], Counter()
                for b in betas:
                    if b == 0:
                        real[+1] += 1
                    elif b == Fr(1, 2):
                        real[-1] += 1
                    elif b < Fr(1, 2):
                        alphas.append(norm_alpha(2 * b))
                out[betas] = (typ, len(S0), tuple(sorted(alphas)), real)
    return list(out.values())


def pair_blocks(rels):
    """(type, weight, constant parts 2e/N) for the relations T_0 of weight at most 6."""
    return [(typ, len(T0), tuple(mod2(Fr(2 * e, N)) for e in T0)) for typ, T0 in rels if len(T0) <= 6]


def _partitions(total, parts, maxpart):
    if total == 0:
        yield ()
        return
    for p in sorted(parts, reverse=True):
        if p <= maxpart and p <= total:
            for rest in _partitions(total - p, parts, p):
                yield (p,) + rest


def decompositions():
    """All decompositions of the weight-12 relation into blocks, as (description, six linear forms)."""
    rels = all_relations()
    SC, PB = self_conjugate_blocks(rels), pair_blocks(rels)
    SC_by_w, PB_by_w = defaultdict(list), defaultdict(list)
    for i, s in enumerate(SC):
        SC_by_w[s[1]].append(i)
    for i, p in enumerate(PB):
        PB_by_w[p[1]].append(i)
    for wp in range(0, 13, 2):  # weight taken by the pairs (T, conj T)
        for ppart in _partitions(wp // 2, sorted(PB_by_w), 6):
            for spart in _partitions(12 - wp, sorted(SC_by_w), 12):
                pc, sc = Counter(ppart), Counter(spart)
                p_opts = [list(combinations_with_replacement(PB_by_w[w], k)) for w, k in sorted(pc.items())]
                s_opts = [list(combinations_with_replacement(SC_by_w[w], k)) for w, k in sorted(sc.items())]
                for pp in product(*p_opts):
                    pbl = [i for grp in pp for i in grp]
                    for ss in product(*s_opts):
                        sbl = [i for grp in ss for i in grp]
                        real = Counter()
                        for i in sbl:
                            real.update(SC[i][3])
                        if real[+1] % 2 or real[-1] % 2:
                            continue
                        forms = [(b, c) for b, i in enumerate(pbl) for c in PB[i][2]]
                        forms += [(None, a) for i in sbl for a in SC[i][2]]
                        forms += [(None, Fr(0))] * (real[+1] // 2) + [(None, Fr(1))] * (real[-1] // 2)
                        assert len(forms) == 6
                        desc = "+".join([PB[i][0] + " pair" for i in pbl] + [SC[i][0] for i in sbl])
                        yield desc, tuple(forms)


def canon_family(forms):
    """A key identifying families with the same set of solutions: constants up to sign and 2Z; for each
    parameter block, the constants up to a common shift and a common sign; blocks up to order."""
    consts = sorted(norm_alpha(c) for b, c in forms if b is None)
    blocks = defaultdict(list)
    for b, c in forms:
        if b is not None:
            blocks[b].append(mod2(c))
    bl = []
    for cs in blocks.values():
        bl.append(min(tuple(sorted(mod2(sg * (c - c0)) for c in cs)) for sg in (1, -1) for c0 in cs))
    return (tuple(consts), tuple(sorted(bl)))


def families():
    """The distinct families: list of (description, forms)."""
    seen = {}
    for desc, forms in decompositions():
        seen.setdefault(canon_family(forms), (desc, forms))
    return list(seen.values())
