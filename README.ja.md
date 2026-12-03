# 正多角形の頂点を結ぶ直線

[English](README.md)

*作業中。まだリリースしていない。*

<p align="center">
<img src="figures/arrangement-12.png" width="480" alt="正12角形の頂点の対をすべて結ぶ直線と、通る直線の本数で色分けした交点">
</p>

正 $n$ 角形の頂点の対をすべて、線分ではなく直線全体で結ぶ。これらの直線が2本以上通る点は、いくつあるだろうか。

多角形の内部に限れば、これは対角線の交点の個数を求める古典的な問題であり、Poonen と Rubinstein が1998年に解いた。このリポジトリでは、辺や対角線を延長した直線が多角形の外部でつくる交点も含め、平面全体の交点を数える。$n$ が奇数なら、答えは $n$ の1つの多項式になる。$n$ が偶数だと3本、4本、最大で7本の直線が1点を通ることがあり、個数は $n$ が $4, 6, 12, 18, 24, 30, 42, 60, 84, 90, 120, 210$ のどれで割り切れるかによって変わる。

上の図は $n=12$ の場合である。灰色の点には2本、色のついた点には3本以上の直線が通り、中心には6本の直径がすべて通る。

## 問題

$n$ 個の頂点から $\binom n2$ 本の直線ができる。平面上の点で、これらの直線が2本以上通るものを「交点」と呼ぶ。交点は次の3種類に分かれる。

- $n$ 個の頂点
- 外接円の内部の点（$I(n)$ 個）
- 外接円の外部の点（$X(n)$ 個）

交点の総数は $V(n)=n+I(n)+X(n)$ である。平行な直線は交わらないものとし、無限遠点は数えない。

| $n$ | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 |
|---|---|---|---|---|---|---|---|---|---|---|
| $V(n)$ | 3 | 5 | 15 | 37 | 91 | 145 | 333 | 471 | 891 | 901 |
| $I(n)$ | 0 | 1 | 5 | 13 | 35 | 49 | 126 | 161 | 330 | 301 |
| $X(n)$ | 0 | 0 | 5 | 18 | 49 | 88 | 198 | 300 | 550 | 588 |

直線の本数は正12角形で66本、正11角形で55本だが、交点の個数はほとんど同じである。$n$ が偶数だと平行な直線が多く、また複数の直線が同じ点を通ることが多いので、交点の個数が減る。

## 既知の結果

### $n$ が奇数の場合

Rigby（1980）は、$n$ が奇数なら、頂点以外で3本の直線が1点を通ることはないことを示した。したがって、頂点以外の交点は、それぞれちょうど1対の直線から生じる。直線の対の個数から、頂点を共有する対と平行な対を除くと、次の式が得られる。

$$V(n)=\frac{n(n^3-7n^2+15n-1)}{8},\qquad I(n)=\binom n4,\qquad X(n)=\frac{n(n-1)(n-3)(2n-7)}{24}.$$

直線配置の有界な辺と有界な領域の個数も同じように求まる。これらの式は Sidorenko（2021）が OEIS に与えた（A146212, A344899, A344857）。

$$E(n)=\frac{n(n-1)(n^2-6n+11)}{4},\qquad F(n)=\frac{(n-1)^2(n^2-5n+8)}{8}.$$

<p align="center">
<img src="figures/arrangement-11.png" width="380" alt="正11角形の直線配置。どの交点にもちょうど2本の直線が通る">
</p>

### 円の内部の点

Poonen と Rubinstein（1998）は、すべての $n$ について対角線の交点の個数を求めた（中心を含む。OEIS A006561）。

$$I(n)=\binom n4+\frac{-5n^3+45n^2-70n+24}{24}\delta_2-\frac{3n}{2}\delta_4+\frac{-45n^2+262n}{6}\delta_6+42n\delta_{12}+60n\delta_{18}+35n\delta_{24}-38n\delta_{30}-82n\delta_{42}-330n\delta_{60}-144n\delta_{84}-96n\delta_{90}-144n\delta_{120}-96n\delta_{210}.$$

ここで、$m\mid n$ のとき $\delta_m=1$、そうでないとき $\delta_m=0$ とする。2人は、対角線が多角形を分ける領域の個数も求めた（A007678）。

証明の鍵は代数的なステップにある。3本の対角線が1点を通ることは、12個の1の冪根のある和が $0$ になることと同値であり、2人はそのような和をすべて分類した。その結果、中心以外の点を通る対角線は高々7本である。

### $n$ が偶数の場合の平面全体

円の外部の交点の個数は、$n$ が偶数の場合には未解決だった。このことは Ryckelynck と Smoch（2025）も指摘している。

## このリポジトリの結果

**論文 I** では、$n$ が偶数の場合の公式を与える。$4$ 以上の偶数 $n$ について、

$$V(n)=\tfrac{1}{24}(3n^4-35n^3+186n^2-232n+24)-5n\delta_4-\tfrac{4n(15n-86)}{3}\delta_6+116n\delta_{12}+168n\delta_{18}+103n\delta_{24}-78n\delta_{30}-186n\delta_{42}-876n\delta_{60}-384n\delta_{84}-240n\delta_{90}-384n\delta_{120}-240n\delta_{210}$$

である。論文 I では、ほかに次の個数も求める。

- 円の外部の交点の個数 $X(n)$
- そのうち、ちょうど $k$ 本の直線が通る点の個数 $x_k(n)$
- 有界な辺と有界な領域の個数（OEIS A146212, A344899, A344857）

円の外部の点を通る直線は高々7本であり、7本の直線が1点を通るのは $30\mid n$ のときに限る。これは、Poonen と Rubinstein が円の内部について見いだしたことと同じである。

<p align="center">
<img src="figures/arrangement-30.png" width="480" alt="正30角形で3本以上の直線が通る点を、直線の本数で色分けした図">
</p>

上の図は $n=30$ の場合である。7本の直線が通る点は、円の内部に30個、外部に30個ある。

**論文 II**（準備中）では、円の内部と外部が似ている理由を説明する。頂点の番号を $k\mapsto uk$（$u$ は $n$ と互いに素）と付け替えても、どの直線が共通の点を通るかは変わらない。一方で、この付け替えによって、円の内部の点が外部に移ることがある。下の図の左では、正18角形の内部の1点を5本の直線が通る。番号を $k\mapsto 5k$ と付け替えると、同じ5本の直線は円の外部の1点を通る（右）。

<p align="center">
<img src="figures/galois-18.png" width="640" alt="正18角形の内部の1点を通る5本の直線と、番号を k から 5k に付け替えたあと円の外部の1点を通る同じ5本の直線">
</p>

| 論文 | 主な主張 | ソース |
|---|---|---|
| I | $n$ が偶数のときの、交点の個数、円の外部でちょうど $k$ 本の直線が通る点の個数、有界な辺と領域の個数 | [English](papers/01-even-polygons/en/even-polygons-en.tex), [日本語](papers/01-even-polygons/ja/even-polygons-ja.tex) |
| II | 多重点のガロア共役と、どの共役でも円の内部にとどまる点 | 準備中 |

## 結果の確かめ方

各主張の状態（手で証明した、計算機援用、Lean で形式化した、数値で確認した）は [CLAIMS.md](CLAIMS.md) にまとめた。論文 I の結果は、互いに独立な3つの方法で確かめている。

**1. 厳密な計算（`proof/`）。** 論文 I の証明には計算のステップがある。スクリプト `proof/run.py` は、Python の標準ライブラリだけを使い、それらを有理数の厳密な演算で実行する。

- Poonen と Rubinstein の表1と、118個の解の族を作り直す。
- 3〜8本の直線の「片」（条件を満たす点の集合を分けた有理多面体）と、その Ehrhart 準多項式を作る。
- 結果を、$2520$ を法とするすべての剰余類で公式と比べる。

**2. 列挙（`verify/`）。** 証明で使う分類を使わずに交点を厳密に列挙し、個数を公式と OEIS に照らし合わせる。

**3. Lean 4 と Mathlib による形式化（`lean/`）。** 次のことを形式化した。

- **幾何から代数への移行。** 複数の直線が1点を通るかどうかは、1の冪根での多項式の条件になる。その帰結として、頂点の番号を $k\mapsto uk$ と付け替えても、どの直線が共通の点を通るかは変わらない（`PolygonLines.common_point_iff_relabel`）。
- **1の冪根の消える和。** Poonen と Rubinstein と論文 I が使う結果として、Mann の定理（`PolygonLines.mann`）、Poonen と Rubinstein の補題2〜4と表1（`PolygonLines.table107`, `PolygonLines.conj_decomp`）、論文 I の118個の族（`PolygonLines.cos_sum_eq_zero_iff`）を形式化した。Poonen と Rubinstein が Mathematica で確かめた場合分けは、Lean のカーネルで検査した。
- **円の外部の個数。** $4$ 以上の偶数 $n$ について、$X(n)$ と $x_k(n)$ は論文 I の公式で与えられ、円の外部で8本の直線が1点を通ることはない。公式を論文と同じ形で書いた主張が `PolygonLines.ExteriorStatement`、その証明が `PolygonLines.exteriorStatement` である。
- **主定理。** $V(n)$ の公式（`PolygonLines.MainStatement`）は、Poonen と Rubinstein による内部の個数 $I(n)$ を仮定として証明した（`PolygonLines.mainStatement_of_PR`）。

形式化していないのは、内部の個数 $I(n)$ そのものと、辺と領域の個数 $E(n)$, $F(n)$ の2つである。

円の外部の個数の証明は、論文 I に沿う。円の外部の点を通る直線は円と「入れ子」の順に交わるので、1点を通る直線の組は、有限個の有理多面体の格子点に対応する。剰余類 $n=2520t+\rho$ ごとに、これらの格子点の個数は $t$ の多項式になる。多面体、その性質の証明書、格子点の個数はデータとして Lean のファイルに書き、Lean のカーネルで検査した（`decide +kernel`。`native_decide` は使わない）。

## 実行方法

```sh
python3 verify/run_all.py          # 標準ライブラリだけで1分以内
python3 verify/run_all.py --long   # n = 420, 840 も（約10分）
python3 proof/run.py               # 標準ライブラリだけで約12分、メモリは 1.6 GB
```

Lean の形式化には2つのターゲットがある。既定のターゲットには一般の定理が入っている。ターゲット `Full` は、データのカーネルによる検査と最終的な定理を足したものである。`Full` のビルドには1コアで約11時間かかり、各ファイルはメモリの上限 6 GB でビルドできる。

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

`scripts/build-papers.sh` は、[CI](.github/workflows/ci.yml) と同じ TeX Live のイメージで PDF を作る。

## 文献

- B. Poonen and M. Rubinstein, The number of intersection points made by the diagonals of a regular polygon, *SIAM J. Discrete Math.* 11 (1998), 135–156.
- J. F. Rigby, Multiple intersections of diagonals of regular polygons, and related topics, *Geom. Dedicata* 9 (1980), 207–238.
- A. Sidorenko, Explicit formulas for odd-indexed terms in A344899, A146212, and A344857, attachment to OEIS, 2021.
- P. Ryckelynck and L. Smoch, Simuorb: a new method for generating and describing the intersection points of clique-arrangements, arXiv:2509.25234, 2025.
- The On-Line Encyclopedia of Integer Sequences, A006561, A007678, A146212, A344857, A344899.

## ライセンス

Lean のコードとスクリプトは [Apache License 2.0](LICENSE)、論文・図・文書は [CC BY 4.0](LICENSE-CC-BY-4.0) とする。
