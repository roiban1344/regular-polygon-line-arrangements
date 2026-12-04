# 正多角形の頂点を結ぶ直線

[English](README.md)

**論文 I** · [English PDF](papers/01-even-polygons/en/even-polygons-en.pdf) · [日本語 PDF](papers/01-even-polygons/ja/even-polygons-ja.pdf) · [リリース一覧](../../releases)

<p align="center">
<img src="figures/arrangement-12.png" width="480" alt="正12角形の頂点の対をすべて結ぶ直線と、通る直線の本数で色分けした交点">
</p>

正 $n$ 角形の頂点の対をすべて、線分ではなく直線全体で結ぶ。これらの直線が2本以上通る点は、いくつあるだろうか。

多角形の内部に限れば、これは対角線の交点を数える古典的な問題である。この問題は Poonen と Rubinstein が1998年に解いた。このリポジトリでは、平面全体の交点を数える。つまり、辺や対角線を延長した直線が多角形の外部でつくる交点も数える。

上の図は $n=12$ の場合である。灰色の点には2本の直線が通り、色のついた点には3本以上が通る。中心には6本の直径がすべて通る。

## 問題

$n$ 個の頂点から $\binom n2$ 本の直線ができる。平面上の点のうち、これらの直線が2本以上通るものを「交点」と呼ぶ。無限遠点は数えないので、平行な直線は交わらない。交点は次の3種類に分かれる。

- $n$ 個の頂点
- 外接円の内部の点（$I(n)$ 個）
- 外接円の外部の点（$X(n)$ 個）

したがって、交点の総数は $V(n)=n+I(n)+X(n)$ である。小さい $n$ での値は次のとおり。

| $n$ | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 |
|---|---|---|---|---|---|---|---|---|---|---|
| $V(n)$ | 3 | 5 | 15 | 37 | 91 | 145 | 333 | 471 | 891 | 901 |
| $I(n)$ | 0 | 1 | 5 | 13 | 35 | 49 | 126 | 161 | 330 | 301 |
| $X(n)$ | 0 | 0 | 5 | 18 | 49 | 88 | 198 | 300 | 550 | 588 |

2本の直線は、頂点を共有するか平行である場合を除いて、頂点以外の点で交わる。$n=11$ では、そのような直線の対は880組ある。後で述べるとおり、$n$ が奇数なら頂点以外で3本の直線が1点を通ることはない。そのため $V(11)=11+880=891$ となる。一方で、$n=12$ ではそのような対が1335組あるのに、交わる点は889個しかない。3本以上の直線が通る点が多いからである。こうして $V(12)=12+889=901$ となる。

$n$ が偶数の場合に難しいのは、このように複数の直線が1点に集まる回数を数えることである。後で示す公式のとおり、答えは $n$ が $2, 4, 6, 12, 18, 24, 30, 42, 60, 84, 90, 120, 210$ のどれで割り切れるかによって決まる。

## 既知の結果

以下、$m\mid n$ のとき $\delta_m=1$、そうでないとき $\delta_m=0$ とする。

### $n$ が奇数の場合

Rigby [2] は、$n$ が奇数なら頂点以外で3本の直線が1点を通ることはないことを示した。したがって、頂点以外の交点は、それぞれちょうど1対の直線から生じる。この対を数えると、次の式が得られる。

```math
V(n)=\frac{n(n^3-7n^2+15n-1)}{8},\qquad I(n)=\binom n4,\qquad X(n)=\frac{n(n-1)(n-3)(2n-7)}{24}.
```

直線配置の有界な辺と有界な領域の個数も、同じように求まる。これらの式は Sidorenko [3] が与えた。

```math
E(n)=\frac{n(n-1)(n^2-6n+11)}{4},\qquad F(n)=\frac{(n-1)^2(n^2-5n+8)}{8}.
```

数列 $V(n)$, $E(n)$, $F(n)$ は、OEIS の [A146212](https://oeis.org/A146212), [A344899](https://oeis.org/A344899), [A344857](https://oeis.org/A344857) である。

<p align="center">
<img src="figures/arrangement-11.png" width="380" alt="正11角形の直線配置。どの交点にもちょうど2本の直線が通る">
</p>

### 円の内部の点

Poonen と Rubinstein [1] は、すべての $n$ について対角線の交点の個数を求めた（中心を含む。[A006561](https://oeis.org/A006561)）。その公式は、奇数と偶数の $n$ を1つの式で扱う。

```math
\begin{aligned}
I(n)={}&\binom n4-\frac{5n^3-45n^2+70n-24}{24}\,\delta_2-\frac{3n}{2}\,\delta_4-\frac{45n^2-262n}{6}\,\delta_6\\
&+42n\,\delta_{12}+60n\,\delta_{18}+35n\,\delta_{24}-38n\,\delta_{30}-82n\,\delta_{42}\\
&-330n\,\delta_{60}-144n\,\delta_{84}-96n\,\delta_{90}-144n\,\delta_{120}-96n\,\delta_{210}.
\end{aligned}
```

2人は、対角線が多角形を分ける領域の個数（[A007678](https://oeis.org/A007678)）も求めた。さらに、各 $k$ について、ちょうど $k$ 本の対角線が通る内部の点の個数も求めた。

証明の鍵は代数的なステップにある。3本の対角線が1点を通ることは、12個の1の冪根のある和が $0$ になることと同値である。Poonen と Rubinstein は、そのような和をすべて分類した。その帰結として、中心以外の点を通る対角線は高々7本である。

### $n$ が偶数の場合の平面全体

$n$ が偶数の場合、円の外部の交点の個数は知られていなかった。Ryckelynck と Smoch [4] も、この場合を未解決の問題として挙げている。

## このリポジトリの結果

### 論文 I: $n$ が偶数の場合の公式

論文 I では、$n$ が偶数の場合の $V(n)$ を求める。これを奇数の場合の式と合わせると、Poonen と Rubinstein の公式と同じ形に書ける。$3$ 以上のすべての $n$ について、次が成り立つ。

```math
\begin{aligned}
V(n)={}&\frac{n(n^3-7n^2+15n-1)}{8}-\frac{14n^3-141n^2+229n-24}{24}\,\delta_2\\
&-5n\,\delta_4-\frac{4n(15n-86)}{3}\,\delta_6+116n\,\delta_{12}+168n\,\delta_{18}+103n\,\delta_{24}\\
&-78n\,\delta_{30}-186n\,\delta_{42}-876n\,\delta_{60}-384n\,\delta_{84}\\
&-240n\,\delta_{90}-384n\,\delta_{120}-240n\,\delta_{210}.
\end{aligned}
```

同様に、円の外部の交点の個数は次のとおりである。

```math
\begin{aligned}
X(n)={}&\frac{n(n-1)(n-3)(2n-7)}{24}-\frac{n(3n^2-32n+53)}{8}\,\delta_2\\
&-\frac{7n}{2}\,\delta_4+n\Bigl(71-\frac{25n}{2}\Bigr)\delta_6+74n\,\delta_{12}+108n\,\delta_{18}+68n\,\delta_{24}\\
&-40n\,\delta_{30}-104n\,\delta_{42}-546n\,\delta_{60}-240n\,\delta_{84}\\
&-144n\,\delta_{90}-240n\,\delta_{120}-144n\,\delta_{210}.
\end{aligned}
```

論文 I では、ほかに次の個数も求める。1つは、円の外部でちょうど $k$ 本の直線が通る点の個数である。もう1つは、直線配置の有界な辺と有界な領域の個数である。

### 円の内部と外部

円の外部の点を通る直線は高々7本である。さらに、7本の直線が1点を通るのは $30\mid n$ のときに限る。この上限は、Poonen と Rubinstein が円の内部の点について示した上限と同じである。

一致するのは上限だけではない。$n$ を $8$ 以上の偶数とし、$n\ne12$ とする。このとき、1点を通る直線の本数の最大値は、円の内部（中心を除く）と外部とで等しい。その値は次のとおりである。

- $6\nmid n$ なら $3$
- $6\mid n$ かつ $30\nmid n$ なら $5$
- $30\mid n$ なら $7$

$n=12$ の場合は、内部も外部も最大値は $4$ である。なお、外部についての主張は論文 I で示した。内部についての主張は、Poonen と Rubinstein による個数から従う。

さらに、点の個数まで一致することもある。$n=30$ での点の分布は次のとおりである。

| 点を通る直線の本数 | 3 | 4 | 5 | 6 | 7 |
|---|---|---|---|---|---|
| 円の内部の点（中心を除く） | 2250 | 420 | 180 | 120 | 30 |
| 円の外部の点 | 4350 | 780 | 240 | 120 | 30 |

<p align="center">
<img src="figures/arrangement-30.png" width="480" alt="正30角形で3本以上の直線が通る点を、直線の本数で色分けした図">
</p>

上の図は、$n=30$ でこれらの点を、通る直線の本数で色分けしたものである。

### 論文 II: 内部と外部が一致する理由

論文 II（準備中）では、この一致の理由を説明する。頂点の番号を $k\mapsto uk$ と付け替える。ここで $u$ は $n$ と互いに素な整数である。このとき、1点を通る直線の組は、付け替えたあとも1点を通る。ただし、その点が円の内部から外部に移ることがある。下の図の左では、正18角形の内部の1点を5本の直線が通っている。番号を $k\mapsto 5k$ と付け替えると、同じ5本の直線は円の外部の1点を通る（右）。

<p align="center">
<img src="figures/galois-18.png" width="640" alt="正18角形の内部の1点を通る5本の直線と、番号を k から 5k に付け替えたあと円の外部の1点を通る同じ5本の直線">
</p>

### 論文の一覧

| 論文 | 主な主張 | ソース |
|---|---|---|
| I | $n$ が偶数のときの、交点の個数、円の外部でちょうど $k$ 本の直線が通る点の個数、有界な辺と領域の個数 | PDF: [English](papers/01-even-polygons/en/even-polygons-en.pdf), [日本語](papers/01-even-polygons/ja/even-polygons-ja.pdf)。TeX: [English](papers/01-even-polygons/en/even-polygons-en.tex), [日本語](papers/01-even-polygons/ja/even-polygons-ja.tex) |
| II | 多重点のガロア共役と、どの共役でも円の内部にとどまる点 | 準備中 |

## 結果の確かめ方

各主張の状態は [CLAIMS.md](CLAIMS.md) にまとめた。状態は、手で証明した、計算機援用、Lean で形式化した、数値で確認した、のいずれかである。論文 I の結果は、互いに独立な3つの方法で確かめている。

**1. 厳密な計算（`proof/`）。** 論文 I の証明には計算のステップがある。スクリプト `proof/run.py` は、それらを有理数の厳密な演算で実行する。使うのは Python の標準ライブラリだけである。具体的には、次のことを行う。

- Poonen と Rubinstein の表1と、118個の解の族を作り直す。
- 3〜8本の直線について、開多面体とその Ehrhart 準多項式を作る。ここで開多面体とは、1点を通る直線の組の弧の長さがなす、相対的に開いた有理多面体のことである。
- 結果を、$2520$ を法とするすべての剰余類で公式と比べる。

**2. 列挙（`verify/`）。** 証明で使う分類を使わずに、交点を厳密に列挙する。そのうえで、個数を公式と OEIS に照らし合わせる。

**3. Lean 4 と Mathlib による形式化（`lean/`）。** 次の結果を形式化した。

- **幾何から代数への移行。** 複数の直線が1点を通るかどうかは、1の冪根での多項式の条件になる。その帰結として、頂点の番号を $k\mapsto uk$ と付け替えても、どの直線が共通の点を通るかは変わらない（`PolygonLines.common_point_iff_relabel`）。
- **1の冪根の消える和。** Poonen と Rubinstein と論文 I が使う結果である。具体的には、Mann の定理（`PolygonLines.mann`）、Poonen と Rubinstein の補題2〜4と表1（`PolygonLines.table107`, `PolygonLines.conj_decomp`）、論文 I の118個の族（`PolygonLines.cos_sum_eq_zero_iff`）を形式化した。Poonen と Rubinstein が Mathematica で確かめた場合分けは、Lean のカーネルで検査した。
- **円の外部の個数。** $4$ 以上の偶数 $n$ について、$X(n)$ と、ちょうど $k$ 本の直線が通る点の個数は、論文 I の公式で与えられる。特に、円の外部で8本の直線が1点を通ることはない。公式を論文と同じ形で書いた主張は `PolygonLines.ExteriorStatement` である。その証明は `PolygonLines.exteriorStatement` である。
- **主定理。** $n$ が偶数の場合の $V(n)$ の公式（`PolygonLines.MainStatement`）は、Poonen と Rubinstein による内部の個数 $I(n)$ を仮定として証明した（`PolygonLines.mainStatement_of_PR`）。

形式化していないのは2つである。内部の個数 $I(n)$ そのものと、辺と領域の個数である。

円の外部の個数の証明は、論文 I に沿う。円の外部の点を通る直線は、円と「入れ子」の順に交わる。そのため、1点を通る直線の組は、有限個の有理多面体の格子点に対応する。剰余類 $n=2520t+\rho$ ごとに、この格子点の個数は $t$ の多項式になる。多面体、その性質の証明書、格子点の個数は、データとして Lean のファイルに書いた。これらは Lean のカーネルが検査する（`decide +kernel`。`native_decide` は使わない）。

## 実行方法

```sh
python3 verify/run_all.py          # 標準ライブラリだけで1分以内
python3 verify/run_all.py --long   # n = 420, 840 も（約10分）
python3 proof/run.py               # 標準ライブラリだけで約15分、メモリは 1.6 GB
```

Lean の形式化には2つのターゲットがある。既定のターゲットには一般の定理が入っている。ターゲット `Full` は、これにデータのカーネルによる検査と最終的な定理を足したものである。`Full` のビルドには1コアで約11時間かかる。各ファイルは 6 GB 以内のメモリでビルドできる。

```sh
cd lean
lake exe cache get              # コンパイル済みの Mathlib を取得
lake build                      # 既定のターゲット
lake env lean Check.lean        # その主張と依存する公理
lake build Full
lake env lean CheckFull.lean    # 最終的な定理と依存する公理
```

## 構成

| パス | 内容 |
|---|---|
| `papers/` | LaTeX のソース（論文と言語ごとのディレクトリ） |
| `verify/` | Python の標準ライブラリによる、厳密な列挙での主張の確認 |
| `proof/` | 論文 I の証明のうち計算のステップ |
| `lean/` | Lean 4 による形式化 |
| `figures/`, `scripts/figures.py` | 図と、それを描くスクリプト（numpy と matplotlib が必要） |
| `data/oeis/` | `verify/` が使う OEIS の b-file |

リポジトリの PDF は、リリースの時点のものである。`scripts/build-papers.sh` は、[CI](.github/workflows/ci.yml) と同じ TeX Live のイメージで、現在のソースから PDF を作る。

## 文献

1. B. Poonen and M. Rubinstein, The number of intersection points made by the diagonals of a regular polygon, *SIAM J. Discrete Math.* 11 (1998), 135–156. [doi:10.1137/S0895480195281246](https://doi.org/10.1137/S0895480195281246), [arXiv:math/9508209](https://arxiv.org/abs/math/9508209)（arXiv 版では、出版版の公式の誤植が訂正されている）
2. J. F. Rigby, Multiple intersections of diagonals of regular polygons, and related topics, *Geom. Dedicata* 9 (1980), 207–238. [doi:10.1007/BF00147438](https://doi.org/10.1007/BF00147438)
3. A. Sidorenko, [Explicit formulas for odd-indexed terms in A344899, A146212, and A344857](https://oeis.org/A344857/a344857.txt), attachment to OEIS, 2021.
4. P. Ryckelynck and L. Smoch, Simuorb: a new method for generating and describing the intersection points of clique-arrangements, 2025. [arXiv:2509.25234](https://arxiv.org/abs/2509.25234)
5. The On-Line Encyclopedia of Integer Sequences: [A006561](https://oeis.org/A006561)（内部の交点）, [A007678](https://oeis.org/A007678)（多角形の内部の領域）, [A146212](https://oeis.org/A146212)（すべての交点）, [A344899](https://oeis.org/A344899)（有界な辺）, [A344857](https://oeis.org/A344857)（有界な領域）

## ライセンス

Lean のコードとスクリプトは [Apache License 2.0](LICENSE)、論文・図・文書は [CC BY 4.0](LICENSE-CC-BY-4.0) とする。
