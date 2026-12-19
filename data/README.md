# Count tables / 個数表

[Paper I](../papers/01-even-polygons/en/even-polygons-en.pdf) · [論文 I](../papers/01-even-polygons/ja/even-polygons-ja.pdf)

## `counts.csv`

The table contains one row per integer $n=3,\ldots,2520$, evaluated from the closed formulas of Paper I (including the known odd case). It covers a common period of the quasi-polynomials. Regenerate it using the Python standard library:

表には $3\le n\le2520$ の各整数に対する個数を収録した。論文 I の公式（奇数の場合は既知の公式）から計算されており、準多項式の共通周期を一巡する。Python 標準ライブラリのみで再生成できる。

```sh
python3 scripts/count_table.py
```

| Column | Meaning / 意味 |
|---|---|
| `n` | Number of vertices / 頂点数 |
| `V` | All finite intersection points, including vertices / 頂点を含む全交点数 |
| `I` | Intersection points inside the circle, including the centre if it is an intersection / 円内の交点数（中心の交点を含む） |
| `X` | Intersection points outside the circle / 円外の交点数 |
| `E`, `F` | Bounded edges and bounded regions / 有界辺数・有界領域数 |
| `b2` | Unordered pairs of lines meeting outside the circle / 円外で交わる直線の非順序対の個数 |
| `x2`–`x7` | Exterior points incident with exactly 2–7 lines / ちょうど2〜7本の直線が通る円外の交点数 |

The generator checks $V=n+I+X$, $E=V+F-1$, $X=\sum_{k=2}^7x_k$ and $b_2=\sum_{k=2}^7\binom{k}{2}x_k$ at each row. The exterior count formulas have a Lean formalization. The separate enumeration in [`verify/`](../verify/) checks representative values, including all even $n\le120$ and $n=168,180,210$.

生成時には各行の上記四つの恒等式を確認する。円外の個数の公式は Lean で形式化されている。別途 [`verify/`](../verify/) の列挙計算により、$120$ 以下のすべての偶数および $n=168,180,210$ で公式との一致が検査される。

## `oeis/`

Reference b-files for [A146212](https://oeis.org/A146212), [A344899](https://oeis.org/A344899) and [A344857](https://oeis.org/A344857), used by the verification script.

## Galois types / ガロア軌道の型

[`galois-types.csv`](galois-types.csv) records the 41 primitive totally crossing four-vertex configurations of Galois orbit size at most two modulo rotation and reflection, excluding pairs of diameters through the centre. The column `d` is the primitive denominator, `g1`–`g4` are positive arc lengths summing to `d`, `orbit_size` is the number of dihedral classes in the orbit, and `kind` is either `kite` or `sporadic`.

[galois-types.csv](galois-types.csv) には、二面体同値類のガロア軌道の大きさが2以下である全共役円内の四頂点配置41型を収録した（中心で交わる二直径を除く）。d は原始分母、g1〜g4 は総和が d となる弧長、orbit_size は軌道に含まれる二面体同値類の個数、kind は凧形または散発型を表す。

```sh
python3 verify/galois_types.py
```

See the finiteness argument in the [Paper II programme](../docs/paper-ii.md) / [論文 II の研究計画](../docs/paper-ii.ja.md).
