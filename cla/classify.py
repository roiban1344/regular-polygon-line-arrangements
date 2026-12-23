"""式 (★) Σ_{j=1}^{6} cos(π α_j) = 0（α_j ∈ Q/2Z）の解の分類（正値性のふるいなし）。

P–R §4 と同じく、12 個の根 e^{±iπα_j} の消える和を極小関係の和に分解する。P–R Lemma 4 により、
共役で閉じた分解が取れる: 各極小関係 S は (a) 自己共役（S̄ = S）か、(b) 共役と対 (T, T̄) になる。

  (a) 自己共役ブロック: S = e(r)·S_0（S_0 は表 1 の標準形, e(β) = exp(2πiβ)）。S̄ = S ⇔ −S_0 ≡ S_0 + 2rN (mod N)。
      r は有限通り。非実の根 β, −β の対が α = 2β を 1 個与える。実の根（β = 0 か 1/2）は「半分」で、
      同じ実の根が全体で偶数個そろって α = 0（根 1 が 2 個）か α = 1（根 −1 が 2 個）になる。
  (b) 対ブロック: T = e(y)·T_0（y は自由）。α = Y + 2e/N（Y = 2y, e ∈ T_0）が w(T) 個。

重さの合計 Σ w(S) + 2 Σ w(T) = 12。結果は「族」: 6 個の α の 1 次式 α_j = Y_{b(j)} + c_j（b(j) = None なら定数）。
α は符号と 2 の倍数の差を除いて考える（cos は偶関数で周期 2）。
"""
from __future__ import annotations

from collections import Counter, defaultdict
from fractions import Fraction as Fr
from itertools import combinations_with_replacement

from cla.relations import N, minimal_relations


def _mod1(q: Fr) -> Fr:
    return q - (q.numerator // q.denominator)


def _mod2(q: Fr) -> Fr:
    q = q - 2 * (q.numerator // (2 * q.denominator))
    return q


def norm_alpha(a: Fr) -> Fr:
    """α を ±, 2Z を除いた代表 [0, 1] に。"""
    a = _mod2(a)
    if a > 1:
        a = 2 - a
    return a


def all_relations():
    T = minimal_relations()
    out = []
    for typ, rels in T.items():
        for r in sorted(rels):
            out.append((typ, r))
    return out


def self_conjugate_blocks(relations=None):
    """自己共役ブロックの一覧: (型, 重さ, 非実の α のリスト, 実の根の Counter{+1: 個数, -1: 個数}, 根の集合)。"""
    out = {}
    for typ, S0 in (all_relations() if relations is None else relations):
        S0set = Counter(S0)
        for c in range(N):
            if Counter((-e) % N for e in S0) != Counter((e + c) % N for e in S0):
                continue
            for r in (Fr(c, 2 * N), Fr(c, 2 * N) + Fr(1, 2)):
                betas = sorted(_mod1(r + Fr(e, N)) for e in S0)
                key = tuple(betas)
                if key in out:
                    continue
                alphas = []
                real = Counter()
                used = Counter()
                bc = Counter(betas)
                for b in betas:
                    if b == 0:
                        real[+1] += 1
                    elif b == Fr(1, 2):
                        real[-1] += 1
                    elif b < Fr(1, 2):
                        # 対 (b, 1-b) の代表
                        alphas.append(norm_alpha(2 * b))
                out[key] = (typ, len(S0), tuple(sorted(alphas)), real, key)
    return list(out.values())


def pair_blocks(relations=None):
    """対ブロックの元: (型, 重さ, 定数部 2e/N のリスト)。T_0 は重さ ≤ 6。"""
    out = []
    for typ, T0 in (all_relations() if relations is None else relations):
        if len(T0) <= 6:
            out.append((typ, len(T0), tuple(_mod2(Fr(2 * e, N)) for e in T0)))
    return out


def families(relations=None):
    """(★) の解の族をすべて列挙する。各族は (説明, α の 1 次式のタプル) で、1 次式は (ブロック番号 or None, 定数)。
    重複（同じ解集合）は後で canon で除く。relations を指定すると、その閉鎖折れ線の目録から生成する。"""
    if relations is not None:
        relations = list(relations)
    SC = self_conjugate_blocks(relations)
    PB = pair_blocks(relations)
    SC_by_w = defaultdict(list)
    for i, s in enumerate(SC):
        SC_by_w[s[1]].append(i)
    PB_by_w = defaultdict(list)
    for i, p in enumerate(PB):
        PB_by_w[p[1]].append(i)

    def partitions(total, parts, maxpart):
        # total を parts（許される重さ）の非増加列に分ける
        if total == 0:
            yield ()
            return
        for p in sorted(parts, reverse=True):
            if p <= maxpart and p <= total:
                for rest in partitions(total - p, parts, p):
                    yield (p,) + rest

    results = []
    sc_weights = sorted(SC_by_w)
    pb_weights = sorted(PB_by_w)
    for wp in range(0, 13, 2):  # 対ブロックが占める重さ（2 Σ w(T)）
        ws = 12 - wp
        for ppart in partitions(wp // 2, pb_weights, 6):
            for spart in partitions(ws, sc_weights, 12):
                # 重さごとに具体的なブロックを重複組合せで選ぶ
                yield from _choose(ppart, spart, PB_by_w, SC_by_w, PB, SC)


def _choose(ppart, spart, PB_by_w, SC_by_w, PB, SC):
    from itertools import product
    pc = Counter(ppart)
    sc = Counter(spart)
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
            forms = []
            for b, i in enumerate(pbl):
                for c in PB[i][2]:
                    forms.append((b, c))
            for i in sbl:
                for a in SC[i][2]:
                    forms.append((None, a))
            forms += [(None, Fr(0))] * (real[+1] // 2) + [(None, Fr(1))] * (real[-1] // 2)
            assert len(forms) == 6, (ppart, spart, forms)
            desc = "+".join([PB[i][0] + "pair" for i in pbl] + [SC[i][0] for i in sbl])
            yield desc, tuple(forms)


def canon_family(forms):
    """族の標準形（数値的に同じ解集合を与えるものを同一視する簡易版）:
    定数の α は norm_alpha、パラメータつきはブロックごとに定数部を平行移動・符号反転・ブロックの並べ替えで正規化。"""
    consts = sorted(norm_alpha(c) for b, c in forms if b is None)
    blocks = defaultdict(list)
    for b, c in forms:
        if b is not None:
            blocks[b].append(_mod2(c))
    bl = []
    for b, cs in blocks.items():
        best = None
        for sgn in (1, -1):
            for c0 in cs:
                key = tuple(sorted(_mod2(sgn * (c - c0)) for c in cs))
                if best is None or key < best:
                    best = key
        bl.append(best)
    return (tuple(consts), tuple(sorted(bl)))


if __name__ == "__main__":
    import time
    t = time.time()
    SC = self_conjugate_blocks()
    print("self-conjugate blocks", len(SC), Counter(s[1] for s in SC))
    fams = {}
    cnt = 0
    for desc, forms in families():
        cnt += 1
        k = canon_family(forms)
        fams.setdefault(k, desc)
    print("decompositions", cnt, "distinct families", len(fams), round(time.time() - t, 1), "s")
    dims = Counter(len(k[1]) for k in fams)
    print("by number of parameters", dims)


def pinned_points(forms):
    """1 径数以上の族に「符号つき和の条件」Σ s_j α_j ≡ 1 (mod 2) を課したとき、パラメータが 1 個だけ係数 ≠ 0 で
    残りの係数が 0 の場合に定まる点（その他のパラメータは自由のまま）を返す。
    戻り値: [(signs, 置き換え後の forms)]。置き換え後は該当ブロックが定数になる。"""
    from itertools import product
    out = []
    blocks = sorted({b for b, c in forms if b is not None})
    for signs in product((1, -1), repeat=6):
        k = Counter()
        C = Fr(0)
        for s, (b, c) in zip(signs, forms):
            C += s * c
            if b is not None:
                k[b] += s
        nz = [b for b in blocks if k[b] != 0]
        if len(nz) != 1:
            continue
        b0 = nz[0]
        kk = k[b0]
        r = 1 - C
        for L in range(abs(kk)):
            Y = _mod2((r + 2 * L) / kk)
            new = tuple((None, _mod2(c + Y)) if b == b0 else (b, c) for b, c in forms)
            out.append((signs, new))
    return out
