"""重さ 12 以下の極小な「消える 1 の冪根の和」（Poonen–Rubinstein の Table 1, 107 個）を構成する。

根は ζ_N^e（N = 2·3·5·7·11 = 2310）の指数 e ∈ Z/N で表し、関係式は指数の多重集合（実際はすべて集合）。
回転（全体に 1 の冪根を掛ける）で同値なものは標準形 canon() で同一視する。

構成（P–R §3）: (S : T_1, ..., T_j) は、T_i を回転して S とちょうど 1 個の根を（i ごとに異なる根で）共有させ、
S から引き、負号を根に繰り込んだもの。P–R Theorem 3 により、表 1 の 107 個が重さ 12 以下の極小関係のすべて。
"""
from __future__ import annotations

from itertools import combinations, product
from collections import defaultdict

N = 2310
HALF = N // 2  # −1 = ζ_N^HALF


def R(p: int) -> tuple[int, ...]:
    return tuple(sorted((N // p) * k for k in range(p)))


def canon(rel) -> tuple[int, ...]:
    """回転の標準形: 各要素を 0 に回して得られるソート列のうち辞書順最小。"""
    rel = list(rel)
    best = None
    for a in set(rel):
        c = tuple(sorted((e - a) % N for e in rel))
        if best is None or c < best:
            best = c
    return best


def rotate(rel, r):
    return tuple(sorted((e + r) % N for e in rel))


def neg(rel):
    return rotate(rel, HALF)


def subtract(S, Ts):
    """(S : T_1..T_j) をすべて作る。Ts は関係式（回転は任意）のリスト。
    各 T_i について T_i の根 t と S の根 s を選び、T_i を s/t 倍に回して s を共有させる（共有はちょうど 1 個）。"""
    out = set()
    S = tuple(S)
    for ss in combinations(range(len(S)), len(Ts)):
        # S のどの根を T_i と共有するか（順序つき: T_i が異なる場合があるので全順列）
        from itertools import permutations
        for perm in set(permutations(ss)):
            choices = []
            for Ti, si in zip(Ts, perm):
                opts = []
                for t in set(Ti):
                    rr = rotate(Ti, (S[si] - t) % N)
                    # ちょうど 1 個だけ共有
                    if len(set(rr) & set(S)) != 1:
                        continue
                    opts.append(rr)
                choices.append(opts)
            for pick in product(*choices):
                rest = [S[k] for k in range(len(S)) if k not in perm]
                ok = True
                for si, rr in zip(perm, pick):
                    for e in rr:
                        if e == S[si]:
                            continue
                        rest.append((e + HALF) % N)
                out.add(canon(rest))
    return out


def minimal_relations():
    """{型名: {標準形}}。"""
    T = {}
    R2, R3, R5, R7, R11 = R(2), R(3), R(5), R(7), R(11)
    T["R2"] = {canon(R2)}
    T["R3"] = {canon(R3)}
    T["R5"] = {canon(R5)}
    T["R7"] = {canon(R7)}
    T["R11"] = {canon(R11)}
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


# P–R Table 1 の個数
TABLE1 = {"R2": 1, "R3": 1, "R5": 1, "(R5:1R3)": 1, "(R5:2R3)": 2, "R7": 1, "(R5:3R3)": 2, "(R7:1R3)": 1,
          "(R5:4R3)": 1, "(R7:2R3)": 3, "(R7:3R3)": 5, "(R7:R5)": 1, "(R7:4R3)": 5, "(R7:R5,R3)": 6,
          "(R7:(R5:R3))": 6, "R11": 1, "(R7:5R3)": 3, "(R7:R5,2R3)": 15, "(R7:(R5:R3),R3)": 36,
          "(R7:(R5:2R3))": 14, "(R11:R3)": 1}


def vanishes(rel) -> bool:
    import cmath
    return abs(sum(cmath.exp(2j * cmath.pi * e / N) for e in rel)) < 1e-9


if __name__ == "__main__":
    T = minimal_relations()
    tot = 0
    for k, v in T.items():
        w = {len(x) for x in v}
        print(f"{k:22s} weight {w} count {len(v)} (P–R {TABLE1[k]})", "OK" if len(v) == TABLE1[k] else "XX",
              all(vanishes(x) for x in v))
        tot += len(v)
    allrels = set().union(*T.values())
    print("total", tot, "distinct", len(allrels))
