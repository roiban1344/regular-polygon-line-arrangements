# 正多角形の頂点を結ぶ直線

[English](README.md)

*作業中。まだリリースしていない。*

正 $n$ 角形の頂点の対をすべて直線で結ぶ。このリポジトリには、これらの直線が多角形の内外でつくる交点についての論文を集める。各論文には、主張を確かめるスクリプトと、一部のステップの Lean 4 による形式化を添える。

| 論文 | 主な主張 | ソース |
|---|---|---|
| I | $n$ が偶数のときの、交点の個数（OEIS A146212）、円の外部でちょうど $k$ 本の直線が通る点の個数、有界な辺と領域の個数（A344899, A344857） | [English](papers/01-even-polygons/en/even-polygons-en.tex), [日本語](papers/01-even-polygons/ja/even-polygons-ja.tex) |
| II | 多重点のガロア共役と、どの共役でも円の内部にとどまる点 | 準備中 |

たとえば、$4$ 以上の偶数 $n$ について、交点の個数は

$$V(n)=\tfrac{1}{24}(3n^4-35n^3+186n^2-232n+24)-5n\delta_4-\tfrac{4n(15n-86)}{3}\delta_6+116n\delta_{12}+168n\delta_{18}+103n\delta_{24}-78n\delta_{30}-186n\delta_{42}-876n\delta_{60}-384n\delta_{84}-240n\delta_{90}-384n\delta_{120}-240n\delta_{210}$$

である。ここで $m\mid n$ のとき $\delta_m=1$、そうでないとき $\delta_m=0$ とする。円の外部の点を通る直線は高々7本で、7本の点があるのは $30\mid n$ のときに限る。

各主張の状態（手で証明した、計算機援用、形式化済み、数値で確認した）は [CLAIMS.md](CLAIMS.md) にまとめた。

## 確かめ方

```sh
python3 verify/run_all.py          # 標準ライブラリだけで1分以内
python3 verify/run_all.py --long   # n = 420, 840 も（約10分）
```

`verify/` は、証明で使う分類を使わずに交点を厳密に列挙し、個数を公式と OEIS に照らし合わせる。

```sh
python3 proof/run.py               # 標準ライブラリだけで約12分、メモリは 1.6 GB
```

`proof/` は、論文 I の証明のうち計算機で行うステップを、有理数の厳密な演算で実行する。Poonen と Rubinstein の表1、118個の解の族、3〜8本の直線の「片」、Ehrhart 準多項式を作り直し、すべての剰余類で公式と比べる。

```sh
cd lean
lake exe cache get   # コンパイル済みの Mathlib を取得
lake build
lake env lean Check.lean
```

`lean/` では、幾何から代数への移行を形式化した。単位円上の点 $a\ne b$ を通る直線上に点 $z$ があることは $z+ab\bar z=a+b$ と同値であり、複数の直線が1点を通るかどうかは原始1の冪根での多項式の条件になる。その帰結として、頂点の番号を $k\mapsto uk$（$u$ は $n$ と互いに素）と付け替えても、どの直線が共通の点を通るかは変わらない（`PolygonLines.common_point_iff_relabel`）。証明で使う「1の冪根の和が $0$ になる仕方」の分類の形式化に向けて、その最初のステップも形式化した。素数 $p$ が $N$ を割らず、$a_i\in\mathbb{Q}(\zeta_N)$ について $\sum_{i<p}a_i\zeta_p^i=0$ ならば、$a_i$ はすべて等しい（`PolygonLines.coeff_eq_of_sum_eq_zero`）。これを使って Mann の定理（Poonen–Rubinstein の補題 1）も形式化した。$c_i$ を有理数、$z_i$ を1の冪根として $\sum_{i\in S}c_iz_i=0$ が成り立ち、空でない真部分和がどれも $0$ でないとする。このとき、平方因子をもたない $m$ で、素因数がすべて項数以下のものがあり、$z_i^m$ はすべて等しい（`PolygonLines.mann`）。どちらの証明も体の拡大次数を使わない。体論から使うのは、原始1の冪根の最小多項式が円分多項式であることだけである。Poonen–Rubinstein は重み $12$ 以下の極小な関係を分類した（表 1）。その途中の補題 2 と補題 3 も形式化した（`PolygonLines.minimal_two_p`、`PolygonLines.structure_of_minimal`）。分類そのものも、定理3の構造の形で形式化した。重みが $12$ 以下の極小な関係はすべて、構成 $(R_p:T_1,\dots,T_j)$ を繰り返して得られる（`PolygonLines.table1`）。この形から、表 1 を明示的な一覧として導いた。重みが $12$ 以下の極小な関係は、どれも一覧の $107$ 個の関係のどれかの回転である（`PolygonLines.table107`）。Poonen–Rubinstein の補題 4 は `PolygonLines.conj_decomp` である。その主張は、重みが $12$ 以下で複素共役で閉じた関係は、それ自身が共役で閉じた極小な関係と、互いに共役な極小な関係の対とに分解できる、というものである。これらを合わせて、論文 I の第 4 節の分類を形式化した。有理数 $\alpha_1,\dots,\alpha_6$ について $\sum_r\cos\pi\alpha_r=0$ となるのは、6つの値 $\cos\pi\alpha_r$ が $118$ 個の族のどれかの元の値と一致するときであり、そのときに限る（`PolygonLines.cos_sum_eq_zero_iff`）。これらの証明に現れる有限個の場合分けは、Poonen と Rubinstein が Mathematica で確かめた場合も含めて、Lean のカーネルが計算で確かめる（`decide +kernel` を使い、`native_decide` は使わない）。`Check.lean` は定理の主張と依存する公理を表示する。論文 I の主定理は `PolygonLines.MainStatement` として書いた。

論文 I の円の外部の個数も形式化した。$4$ 以上の偶数 $n$ について、円の外部の交点の個数と、そのうちちょうど $k$ 本（$2\le k\le 7$）の直線が通る点の個数は、論文 I の公式に等しい。公式を論文と同じ形で書いた主張は `PolygonLines.ExteriorStatement`、その証明は `PolygonLines.exteriorStatement` である。円の外部で $8$ 本の直線が1点を通ることはない（`PolygonLines.FL.card_Lset_ge8`）。円の内部の交点の個数についての Poonen と Rubinstein の公式を仮定に足すと、主定理が従う（`PolygonLines.mainStatement_of_PR`）。証明は論文 I の5〜7節に沿う。円の外部の点を通る直線は入れ子の列をなす。$j$ 本の直線の入れ子の列で1点を通るものは、「平坦」（整数係数の1次方程式系の解集合）の和集合の格子点であり、この和集合は $3$ 本の場合から1本ずつ順に作られる。各平坦の格子点の個数は $n$ の閉じた式で表され、剰余類 $n=2520t+\rho$ ごとに $t$ の多項式になる。そのため、すべての偶数 $\rho$ について5つの $t$ で公式と照合すれば足りる。データ（平坦、その交わり、和集合の Möbius 係数、空であることの証明書、格子点のパラメータ表示）は Python のスクリプトで作り、Lean のカーネルで検査する。

```sh
lake build Full                # 1コアで約11時間、各ファイルはメモリの上限 6 GB でビルドする
lake env lean CheckFull.lean
```

既定のターゲット `PolygonLines` には一般の定理が入っている。ターゲット `Full` は、データのカーネルによる検査と最終的な定理を足したものである。`CheckFull.lean` はそれらの主張と依存する公理を表示する。

## 構成

| パス | 内容 |
|---|---|
| `papers/` | LaTeX のソース（論文と言語ごとのディレクトリ） |
| `verify/` | Python の標準ライブラリによる主張の確認 |
| `proof/` | 論文 I の証明のうち計算機で行うステップ |
| `lean/` | Lean 4 による形式化 |
| `figures/`, `scripts/figures.py` | 図と、それを描くスクリプト（numpy と matplotlib が必要） |
| `data/oeis/` | `verify/` が使う OEIS の b-file |

`scripts/build-papers.sh` は、[CI](.github/workflows/ci.yml) と同じ TeX Live のイメージで PDF を作る。

## ライセンス

Lean のコードとスクリプトは [Apache License 2.0](LICENSE)、論文・図・文書は [CC BY 4.0](LICENSE-CC-BY-4.0) とする。
