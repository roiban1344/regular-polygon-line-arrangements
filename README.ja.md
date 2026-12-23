# 正多角形の頂点を結ぶ直線配置

[English](README.md) · [論文 I（PDF）](papers/01-even-polygons/ja/even-polygons-ja.pdf) · [個数表](data/counts.csv) · [論文 II（PDF）](papers/02-galois-orbits/ja/galois-orbits-ja.pdf) · [論文 III（PDF）](papers/03-moment-simplices/ja/moment-simplices-ja.pdf) · [論文 IV（PDF）](papers/04-fermat-characters/ja/fermat-characters-ja.pdf) · [論文 VI（PDF）](papers/06-hodge-matchings/ja/hodge-matchings-ja.pdf) · [論文 VII（PDF）](papers/07-costas-separation/ja/costas-separation-ja.pdf) · [論文 VIII（PDF）](papers/08-surface-generation/ja/surface-generation-ja.pdf) · [論文 X（PDF）](papers/10-root-polytope-intersections/ja/root-polytope-intersections-ja.pdf) · [論文 XI（PDF）](papers/11-cyclotomic-intersections/ja/cyclotomic-intersections-ja.pdf)

正 $n$ 角形の相異なる2頂点を通る直線をすべて引いたとき、平面内には何個の交点が生じるだろうか。

正29角形の交点は **68,643個**、正30角形の交点は **51,661個**である。頂点数が増えたにもかかわらず、交点数は減少する。偶数の場合には平行な直線対が多く、3本以上の直線が1点で交わる配置も、$n$ の約数に応じて多数現れる。

<p align="center">
  <img src="figures/arithmetic-counts.png" width="850" alt="n=20から40までの全交点数と、円外で6本または7本の直線が通る交点数をnで除した値">
</p>

論文 I では、[Ryckelynck と Smoch（2025）](https://arxiv.org/abs/2509.25234) が未解決の問題として挙げた偶数の場合を解決し、直線配置全体の個数を閉じた式で与える。円外の公式は Lean 4 でも形式化されている。円外の1点を通る直線は高々7本であり、その上限が達成されるのは $n$ が30の倍数である場合に限られる。

<p align="center">
  <img src="figures/seven-lines.png" width="480" alt="正30角形の円外で7本の直線が交わる配置。端点の番号を示す">
</p>

*正30角形の円外の1点に7本の直線が集まる配置。図と論文 I に端点の番号を示した。*

## 研究を読む

| 論文 | テーマ | 資料 |
|---|---|---|
| I | 交点数の公式と内部公式の直接導出 | [日本語 PDF](papers/01-even-polygons/ja/even-polygons-ja.pdf) · [English PDF](papers/01-even-polygons/en/even-polygons-en.pdf) · [日本語 TeX](papers/01-even-polygons/ja/even-polygons-ja.tex) · [English TeX](papers/01-even-polygons/en/even-polygons-en.tex) · [係数表](data/pr-direct-coefficients.csv) |
| II | 交点のガロア軌道と、すべての共役が円内にある配置 | [日本語 PDF](papers/02-galois-orbits/ja/galois-orbits-ja.pdf) · [English PDF](papers/02-galois-orbits/en/galois-orbits-en.pdf) · [今後の研究](docs/paper-ii.ja.md) |
| III | モーメント単体と有限鏡映群 | [日本語 PDF](papers/03-moment-simplices/ja/moment-simplices-ja.pdf) · [English PDF](papers/03-moment-simplices/en/moment-simplices-en.pdf) · [今後の研究](docs/paper-iii.ja.md) |
| IV | ガロア符号とフェルマー曲面 | [日本語 PDF](papers/04-fermat-characters/ja/fermat-characters-ja.pdf) · [English PDF](papers/04-fermat-characters/en/fermat-characters-en.pdf) · [例外指標の目録](data/fermat-exceptional-characters.csv) |
| VI | フェルマー指標と高階超幾何局所系のホッジ数 | [日本語 PDF](papers/06-hodge-matchings/ja/hodge-matchings-ja.pdf) · [English PDF](papers/06-hodge-matchings/en/hodge-matchings-en.pdf) · [幅の分布](data/hodge-width-distribution.csv) |
| VII | 全共役分離配置の完全分類と Welch–Ruzsa の Sidon 集合 | [日本語 PDF](papers/07-costas-separation/ja/costas-separation-ja.pdf) · [English PDF](papers/07-costas-separation/en/costas-separation-en.pdf) · [階数6の目録](data/separated-rank-six-types.csv) · [階数5の目録](data/separated-rank-five-types.csv) · [階数3の例外型](data/separated-rank-three-exceptional-types.csv) · [階数4の目録](data/separated-rank-four-types.csv) · [不等点数の計数](data/asymmetric-separation-coefficients.csv) |
| VIII | フェルマー曲面によるホッジ指標加群の生成の全次数分類 | [日本語 PDF](papers/08-surface-generation/ja/surface-generation-ja.pdf) · [English PDF](papers/08-surface-generation/en/surface-generation-en.pdf) · [階数表](data/surface-generation-ranks.csv) |
| X | 根多面体と正多胞体の頂点を結ぶ直線の交点 | [日本語 PDF](papers/10-root-polytope-intersections/ja/root-polytope-intersections-ja.pdf) · [English PDF](papers/10-root-polytope-intersections/en/root-polytope-intersections-en.pdf) · [極値の断面](papers/10-root-polytope-intersections/certificates/120-cell-extremal-sections.csv) |
| XI | 任意の実アーベル体での正多角形の交点と円分多面体への持ち上げ | [日本語 PDF](papers/11-cyclotomic-intersections/ja/cyclotomic-intersections-ja.pdf) · [English PDF](papers/11-cyclotomic-intersections/en/cyclotomic-intersections-en.pdf) · [係数体付き個数](data/cyclotomic-parameter-counts.csv) |
| XII | 有理二乗半径と円分Weil数 | [日本語 PDF](papers/12-cyclotomic-weil-numbers/ja/cyclotomic-weil-numbers-ja.pdf) · [English PDF](papers/12-cyclotomic-weil-numbers/en/cyclotomic-weil-numbers-en.pdf) · [再現資料](papers/12-cyclotomic-weil-numbers/README.md) |
| XIII | Fermat曲面の幾何学的Picard数 | [日本語 PDF](papers/13-fermat-picard/ja/fermat-picard-ja.pdf) · [English PDF](papers/13-fermat-picard/en/fermat-picard-en.pdf) · [再現資料](papers/13-fermat-picard/README.md) |
| XV | 正多角形の内外の交点公式の初等的導出 | [日本語 PDF](papers/15-elementary-polygon-intersections/ja/elementary-intersections-ja.pdf) · [English PDF](papers/15-elementary-polygon-intersections/en/elementary-intersections-en.pdf) · [再現資料](papers/15-elementary-polygon-intersections/README.md) |

旧論文 V は論文 I に、旧論文 IX は論文 VII に統合した。参照の継続性のため、既存の論文番号と主張 ID を維持する。

- [論文シリーズの執筆規則](papers/WRITING-GUIDE.md)
- [図解による読書案内](docs/reading-guide.ja.md)では、正多角形の弦からホッジ理論までの研究の流れを説明する。
- 定理と公式の全体像は、論文 I の第1節および[個数表](data/README.md)。
- 証明の幾何学的な発想は、後述の具体例および論文 I の第5〜7節。
- 計算機援用証明と形式化の再現方法は、[再現手順](docs/reproduction.md)および[主張と根拠の対応表](CLAIMS.md)。
- [リリース一覧](../../releases)から公開時点の版を参照できる。

## 直線配置と交点数

$n$ 個の頂点を結ぶ $\binom n2$ 本の直線を考える。円周上の交点は頂点に限られる。外接円の内部、外部の交点数をそれぞれ $I(n)$、$X(n)$ とし、円外でちょうど $k$ 本の直線が通る点の個数を $x_k(n)$ とすると、

```math
V(n)=n+I(n)+X(n),\qquad X(n)=\sum_{k=2}^{7}x_k(n).
```

と表される。有界な辺と領域の個数をそれぞれ $E(n)$、$F(n)$ とする。以下は代表的な値であり、[CSV 個数表](data/counts.csv)には $3\le n\le2520$ の値を収録した。

| $n$ | $I(n)$ | $X(n)$ | $V(n)$ | $E(n)$ | $F(n)$ |
|---:|---:|---:|---:|---:|---:|
| 4 | 1 | 0 | 5 | 8 | 4 |
| 6 | 13 | 18 | 37 | 78 | 42 |
| 11 | 330 | 550 | 891 | 1,815 | 925 |
| 12 | 301 | 588 | 901 | 2,052 | 1,152 |
| 29 | 23,751 | 44,863 | 68,643 | 137,634 | 68,992 |
| 30 | 16,801 | 34,830 | 51,661 | 115,230 | 63,570 |
| 60 | 405,181 | 811,380 | 1,216,621 | 2,535,060 | 1,318,440 |
| 210 | 76,524,421 | 152,446,980 | 228,971,611 | 460,938,870 | 231,967,260 |

## 論文 I の主結果

外接円の内部の交点数は Poonen と Rubinstein（1998）により求められている。また、Rigby の定理により、奇数の場合には頂点以外の交点を通る直線が2本に限られる。この事実に基づき、平面全体の個数の公式が Sidorenko（2021）によって与えられた。論文 I の新しい結果は偶数の場合の円外の交点数と重複度別の個数であり、これらから全交点数、有界辺数および有界領域数が導かれる。

$m\mid n$ のとき $\delta_m(n)=1$、それ以外の場合に $\delta_m(n)=0$ と定める。偶数と奇数の公式を統合すると、$n\ge3$ のすべての整数に対して全交点数は次式で与えられる。

```math
\begin{aligned}
V(n)={}&\frac{n(n^3-7n^2+15n-1)}{8}-\frac{14n^3-141n^2+229n-24}{24}\,\delta_2\\
&-5n\,\delta_4-\frac{4n(15n-86)}{3}\,\delta_6+116n\,\delta_{12}+168n\,\delta_{18}+103n\,\delta_{24}\\
&-78n\,\delta_{30}-186n\,\delta_{42}-876n\,\delta_{60}-384n\,\delta_{84}\\
&-240n\,\delta_{90}-384n\,\delta_{120}-240n\,\delta_{210}.
\end{aligned}
```

円外の交点数も、$n\ge3$ のすべての整数に対して次式で与えられる。

```math
\begin{aligned}
X(n)={}&\frac{n(n-1)(n-3)(2n-7)}{24}-\frac{n(3n^2-32n+53)}{8}\,\delta_2\\
&-\frac{7n}{2}\,\delta_4+n\Bigl(71-\frac{25n}{2}\Bigr)\delta_6+74n\,\delta_{12}+108n\,\delta_{18}+68n\,\delta_{24}\\
&-40n\,\delta_{30}-104n\,\delta_{42}-546n\,\delta_{60}-240n\,\delta_{84}\\
&-144n\,\delta_{90}-240n\,\delta_{120}-144n\,\delta_{210}.
\end{aligned}
```

これらは共通周期 $2520$ の準多項式であり、$n$ の剰余類ごとに多項式として表される。大きな約数に対応する補正項は孤立した幾何学的配置に由来し、正の次元をもつ共点配置の族は高次の項に寄与する。

### 内外の重複度の一致

$n\ge8$ を偶数とする。円外の交点を通る直線の本数の最大値は、中心を除く円内の交点における最大値と一致する。

| 条件 | 最大値 |
|---|---:|
| $6\nmid n$ | 3 |
| $6\mid n$、$30\nmid n$、$n\ne12$ | 5 |
| $n=12$ | 4 |
| $30\mid n$ | 7 |

$n=4$ の場合には円外に交点が存在せず、$n=6$ の場合には円外の最大重複度が2になる。特に、

```math
x_6(n)=4n(\delta_{30}-\delta_{60}),\qquad x_7(n)=n(\delta_{30}+4\delta_{60}).
```

これら2式は、Poonen と Rubinstein による中心を除いた円内の交点数の公式と一致する。$n=30$ の場合、重複度別の個数は次のようになる。

| $k$ | 2 | 3 | 4 | 5 | 6 | 7 |
|---|---:|---:|---:|---:|---:|---:|
| 円内（中心を除く） | 13,800 | 2,250 | 420 | 180 | 120 | 30 |
| 円外 | 29,310 | 4,350 | 780 | 240 | 120 | 30 |

<p align="center">
  <img src="figures/arrangement-30.png" width="460" alt="正30角形の内外の多重点を重複度別に色分けした図">
</p>

## 格子点を数える理由

円外の1点を通る直線の端点は、円周上で $a_1,a_2,\ldots,a_k,b_k,\ldots,b_2,b_1$ の順に入れ子状に並ぶ。したがって、隣り合う端点の間の弧長 $g_1,\ldots,g_{2k}$（辺数を単位とする）によって直線の配置を記述できる。これを $n$ で除したものを正規化座標 $G$ とする。

<p align="center">
  <img src="figures/geometry-to-lattice.png" width="850" alt="正12角形の3本の共点直線と、対応する2次元多面体の格子点。平行な配置を除外している">
</p>

左図の3本の直線に対応する弧の列は $(1,1,3,2,2,3)$ である。この列の正規化座標の属する2次元多面体は

```math
G=(u,u,v,w,w),\qquad u,v,w>0,\qquad u+v+w=\tfrac12.
```

と記述される。偶数 $n$ に対し、この開多面体を $n$ 倍した図形の格子点数は $\binom{n/2-1}{2}$ である。ただし、最初の2直線が平行となる条件 $u=w$ を除外する必要がある。$n=12$ では10個の格子点のうち2個が平行条件を満たすため、この多面体に属する共点な弧の列は8個になる。

証明ではこの例を一般化する。3本の直線の共点条件は有理数を変数とする三角方程式に帰着され、その解は118個の族に分類される。各族から得られる1次条件を整理すると、平行条件を除く前に2,614個の多面体が得られる。さらに直線の本数を増やすと、7本の場合には孤立した10個の配置となり、8本の場合には共点配置が存在しない。Ehrhart 理論による格子点の計数、Möbius 反転による重複の処理、および2項反転を通じて交点数の公式が導かれる。

### 論文 I — Poonen–Rubinstein の内部交点公式の係数を直接求める

Poonen と Rubinstein は、内部交点数の公式の形を制限した後、有限個の頂点数に対する交点数から各係数を決定した。論文 I では同論文の3弦の共点配置の分類から高重複度の配置を構成し、正整数の組成および有理端点をもつ区間の格子点数を閉形式で計算した。メビウス反転と2項反転によって係数が多項式補間を用いずに得られる。

<p align="center"><img src="figures/pr-coefficient-contributions.png" width="730" alt="内部交点数の30と60の約数条件に対応する係数への共点対角線の組の寄与"></p>

例えば非中心の円内の点で交わる $j$ 本の対角線の組の個数を $b_j$ とすると、$I(n)$ における $n\delta_{30}$ の係数は $b_3,\ldots,b_7$ の寄与から

```math
-2\cdot96+3\cdot95-4\cdot45+5\cdot11-6\cdot1=-38
```

と求まる。内部交点数、領域数および重複度別の公式の全係数について一致を確認した。[論文 I](papers/01-even-polygons/ja/even-polygons-ja.pdf)および[全係数表](data/pr-direct-coefficients.csv)に計数の詳細を示した。

## 論文 II — ガロア軌道

頂点番号を $k\mapsto uk$（$\gcd(u,n)=1$）と付け替えても、直線の共点性が保たれる。このガロア作用は交点の重複度を保存する一方、交点を円の内側から外側へ移す場合がある。

<p align="center">
  <img src="figures/galois-18.png" width="720" alt="正18角形の内部で5本の直線が交わる配置と、頂点番号を5倍した円外の共役な配置">
</p>

論文 II では、すべてのガロア共役が円内にある交点を完全に分類し、重複度別の個数を決定した。証明の鍵は、交点 $P$ と有限線形群との関係である。2本の共点直線に付随するコンパニオン行列はエルミート形式

```math
H(P)=\begin{pmatrix}1&P\\\overline P&1\end{pmatrix}
```

を保存する。すべての共役が円内にあることは、この2行列の生成する群が有限であることと同値である。有限射影線形群の分類を利用すると、凧形の族と次の30型に帰着される。

| 射影群 | 凧形以外の配置の型数 |
|---|---:|
| 正四面体群 $A_4$ | 3 |
| 正八面体群 $S_4$ | 5 |
| 正二十面体群 $A_5$ | 22 |

<p align="center"><img src="figures/totally-interior-types.png" width="730" alt="すべての共役で対角線が交差する凧形以外の30型"></p>

中心を除き、すべての共役が円内にある交点の個数を $T(n)$ とすると、偶数 $n$ の場合は

```math
\begin{aligned}
T(n)={}&\frac{n(n-2)}4-\frac n2\delta_4\\
&+n(\delta_6+2\delta_{10}+2\delta_{12}+2\delta_{20}+\delta_{24}+4\delta_{30}+4\delta_{60})
\end{aligned}
```

であり、奇数 $n$ では $T(n)=6n\delta_{15}$ となる。重複度別の公式および6・7重点のガロア軌道の完全分類は[論文 II](papers/02-galois-orbits/ja/galois-orbits-ja.pdf)に示した。[今後の研究課題](docs/paper-ii.ja.md)では、全共役が円外にある交点、共役が円内にある割合の分布、論文 III で実現された高階への拡張を考察する。

## 論文 III — 正多面体から複素鏡映群へ

すべての共役が円内にある非中心交点に対して、コンパニオン行列を定める2つのベクトルを射影化すると、同一の有限回転群の軌道に属する球面上の2点 $p,q$ が得られる。このとき、1の冪根を端点とし交点を通るすべての弦の本数は $p$ の安定化群の位数に等しく、交点の半径二乗は

```math
|P|^2=\frac{1+p\cdot q}{2}
```

となる。

<p align="center"><img src="figures/icosahedron-chords.png" width="800" alt="正二十面体の頂点対と、それに対応する正60角形の5本の共点弦"></p>

5重点の2つの型は、正二十面体の頂点の内積 $\pm1/\sqrt5$ から生じる。さらに3つの二重多面体群の四元数表示から、凧形以外の弦対を含む全弦集合17型およびその厳密な半径が直接得られた。[全弦集合のデータ](data/binary-polyhedral-chords.csv)を参照されたい。二重正二十面体群は4次元の正多胞体である600胞体の頂点としても実現される。

高階への拡張では、弦を三角モーメント曲線

```math
M_r(\lambda)=(\lambda,\lambda^2,\ldots,\lambda^{r-1}),\qquad \lambda\in\mu_\infty
```

上の $r$ 点を頂点とする単体に置き換える。相対内部の共通点 $z=(z_1,\ldots,z_{r-1})$ により、テプリッツ型エルミート形式 $H(z)=(z_{j-i})$（$z_0=1,\ z_{-j}=\overline{z_j}$）が定まる。全共役で正定値であれば、対応するコンパニオン行列が生成する群は有限ユニタリ群となる。非零のモーメントについて $b=\gcd(r,\{j:z_j\ne0\})$、還元後の階数を $d=r/b$ とすると、1の冪根全体を許した場合でも共通点をもつ単体数には次の鋭い上限が成立する。

| 還元後の階数 | 単体数の上限 |
|---|---:|
| 2 | 5 |
| 3 または 4 | 3 |
| 5 以上 | 2 |

この上限は有限原始複素鏡映群の分類から導かれる。階数3および4では、それぞれ例外的な鏡映群 $G_{25}$ と $G_{32}$ を利用し、上限を達成する具体例が得られた。

<p align="center"><img src="figures/moment-spectra.png" width="760" alt="階数3と4における、互いに交互に並ぶ3つのスペクトル"></p>

各色は1つの単体に対応し、3つの単体はどのガロア共役においても相対内部に共通点をもつ。[論文 III](papers/03-moment-simplices/ja/moment-simplices-ja.pdf)ではこの上限を証明するとともに、階数3・4の原始的な3重交点の型が有限個であることを示した。[今後の研究課題](docs/paper-iii.ja.md)ではその完全分類に向けた手順を述べる。

## 論文 IV — 弦交点とフェルマー曲面

2弦の端点角を $(0,x),(y,z)$ に正規化すると、4つの有向弧長

```math
(b_0,b_1,b_2,b_3)=(y,x-y,z-x,-z)
```

がフェルマー曲面 $X_n: Z_0^n+Z_1^n+Z_2^n+Z_3^n=0$ の指標を与える。全共役で円外にある条件が非分解ホッジ指標の条件と一致し、青木・塩田の分類によって32個の弦対の1次元族と101個の例外軌道が得られる。例外型の原始分母は180以下である。

<p align="center"><img src="figures/totally-exterior-families.png" width="840" alt="すべての共役で円外に交点をもつ弦対の4系列"></p>

この対応により、曲面のピカール数と、全共役円外点で交わる2直線の組の個数 $B^-_2(n)$ の間に次の恒等式が成立する。

```math
\rho(X_n)=1+3(n-1)(n-2)+\delta_2(n)+\frac{8}{n} B^-_2(n).
```

重複度3以上の全弦集合は1の冪根による回転を除いて173型（3重点167型、4重点2型、5重点4型）に分類された。任意の $n$ に対する全共役円外点の個数の公式が得られ、2次の項は

```math
T^-(n)=(3\delta_2(n)+\delta_3(n))n^2+O(n)
```

である。[係数表](data/totally-exterior-coefficients.csv)および[高重複度の全弦集合](data/totally-exterior-multiple-types.csv)を参照されたい。さらに McMullen (2025) の三角形のモジュライ空間における分岐密度との同一視により、共役が円内になる割合の分布が1/3に集中することも示した。[論文 IV](papers/04-fermat-characters/ja/fermat-characters-ja.pdf)に証明を記載した。

## 論文 VI — 円周上の完全マッチングとホッジ数

2組の $r$ 頂点について、青から橙へ、橙から青へという2つの完全マッチングを選ぶ。有向弧長から次元 $2r-2$ のフェルマー多様体の指標が得られる。これらの指標のホッジ型から構成した多項式の根の重複度は、超幾何局所系のすべてのホッジ数を復元する。全共役で2組の頂点が別々の円弧に収まる配置の階数は高々6であり、上限は正42角形で達成される。

<p align="center"><img src="figures/separated-rank-six.png" width="730" alt="正42角形上の階数6の分離配置の3つのガロア共役"></p>

[論文 VI](papers/06-hodge-matchings/ja/hodge-matchings-ja.pdf) に証明とホッジ幅の確率分布の公式を記載した。[図解による読書案内](docs/reading-guide.ja.md) では弦の交点からホッジ構造に至る一連の対応を紹介する。

## 論文 VII — 全共役分離配置の完全分類と42の有限体的な構造

階数6の全共役分離配置は回転・色交換を除いて2型、ガロア作用まで含めるとただ1型である。この配置は有限体 $\mathbb F_7$ の原始根の指数グラフを中国剰余定理で円周上に移した Welch–Ruzsa の巡回 Sidon 集合に一致する。さらに奇素数 $p\ge11$ ではこの構成が開半円に収まることをフーリエ多項式の非負性により排除した。

<p align="center"><img src="figures/costas-rank-six.png" width="735" alt="有限体F7上のWelchのグラフと同じ残基の正42角形の配置"></p>

階数5も完全分類され、最小分母20、24、30、42、60の57個の回転・色交換同値類と10個のガロア軌道が得られる。総数は $n([20\mid n]+[24\mid n]+4[30\mid n]+36[42\mid n]+2[60\mid n])$ である。分母42の配置はすべて一意に階数6へ拡張でき、拡張可能な配置はこれらに限られる。

### 有限個の型から無限族へ

階数4の配置は639個の回転・色交換同値類、101個のガロア軌道に分類される。階数3ではただ1つの1パラメータ族 $A_t=\{0,t,1/2-t\}$、$B_t=A_t+1/2$ が現れ、さらに3590型（421ガロア軌道）が存在する。このため偶数 $n$ において階数3の配置数は $n$ の2次のオーダーとなる。階数4から6の配置数は1次のオーダーである。

<p align="center"><img src="figures/rank-three-family.png" width="735" alt="異なる正多角形に現れる半回転による1パラメータ族の3つの例"></p>

階数6の配置の1色の任意の3点から、配置全体が一意に定まることを Sidon 性により証明した。階数6まで拡張可能な階数 $r=3,4,5$ の配置はちょうど $n\binom{6}{r}^2[42\mid n]$ 個である。この充填は任意の位数 $q\ge4$ の有限体に一般化され、行と列がすべて相異なる3点組のうち $2/(q-2)$ を覆う。拡張により最小分母が大きくなる場合もあり、例えば正10角形上の階数4の配置は正20角形上で2通り階数5に拡張できる。

<p align="center"><img src="figures/rank-four-degree-lift.png" width="735" alt="正10角形上の階数4の配置と、正20角形における2つの階数5への拡張"></p>

2色の点数が異なる場合も完全に計数した。少ない側が2、3、4、5、6点のとき、他方の点数の鋭い上限はそれぞれ **34、9、6、6、6** である。2点と34点、3点と9点の配置の最小分母はそれぞれ360、60であり、個数は $n[360\mid n]$、$9n[60\mid n]$ となる。3点・9点の1つの達成例は、$A=\{-1/6,0,1/6\}$ とし、$B$ を位数2から5までの原始1の冪根の角度すべてで構成したものである。

<p align="center"><img src="figures/asymmetric-extremal.png" width="735" alt="正360角形・正60角形・正42角形の点数の異なる上限達成配置"></p>

## 論文 VIII — 曲面指標で全生成できる次数

フェルマー曲面の完全分類を用いて、曲面由来のホッジ指標の部分群の階数をすべての次数について決定した。$2^a3^b$、素数、素数の2倍のほか、固定次数で全生成される次数は15、20、21、28、30、42、60、66、78、84で尽くされる。持ち上げを許すと33と39が加わる。また Welch–Ruzsa の配置から得た弦対と2、3分布関係により、次数6、20、42のホッジ指標加群が全生成されることを示した。これは明示した代数的構成による生成の分類であり、高次元のサイクルの一般の代数性はさらに研究する課題である。

<p align="center"><img src="figures/surface-generation-deficiency.png" width="735" alt="次数ごとの曲面指標部分群の階数の不足と、持ち上げによる改善"></p>

## 結果の再現

```sh
python3 verify/run_all.py        # 列挙による独立な照合
python3 scripts/count_table.py   # 公式からCSVを再生成
python3 proof/run.py             # 厳密な有理数演算による証明の計算
python3 verify/totally_interior.py
python3 verify/high_multiplicity.py
python3 verify/binary_polyhedra.py
python3 verify/moment_examples.py
python3 verify/triangle_orbits.py --max-denominator 180
python3 verify/fermat_exterior.py  # python-flint
python3 proof/interior_direct.py
python3 verify/hodge_matchings.py --widths-output /tmp/widths.csv --characters-output /tmp/characters.csv
python3 verify/separated_chords.py
python3 verify/costas_separation.py --output /tmp/separated-rank-six-types.csv
python3 verify/rank_five_separation.py --output /tmp/separated-rank-five-types.csv
python3 verify/lower_rank_separation.py --output-dir /tmp/lower-rank-types --check-polygons 10 21 42 60
python3 verify/asymmetric_separation.py --output-dir /tmp/asymmetric-types --check-polygons
python3 verify/surface_generation.py --coefficients-output /tmp/surface-coefficients.csv --ranks-output /tmp/surface-ranks.csv
python3 verify/hodge_length_obstructions.py
```

円外の公式は Lean における `PolygonLines.exteriorStatement`（ターゲット `Full`）として証明されている。全交点数の定理 `PolygonLines.mainStatement_of_PR` は、Poonen と Rubinstein の内部の公式を仮定とする。論文 IV の円分体計算には python-flint を使用する。各結果の証明状況は [CLAIMS.md](CLAIMS.md) を、ビルドコマンドと証明の依存関係は[再現手順](docs/reproduction.md)を参照されたい。

| パス | 内容 |
|---|---|
| [papers/](papers/) | 英語・日本語の論文と TeX ソース |
| [data/](data/) | 公式に基づく個数表と OEIS の参照データ |
| [figures/](figures/) | 配置図およびグラフ |
| [scripts/](scripts/) | 図・データ・PDF の生成 |
| [proof/](proof/) | 有理多面体と準多項式の厳密計算 |
| [verify/](verify/) | 列挙による照合と公式 |
| [lean/](lean/) | Lean 4 / Mathlib の証明と証明書 |
| [docs/](docs/) | 研究計画と再現手順 |

## 文献

1. B. Poonen and M. Rubinstein, The number of intersection points made by the diagonals of a regular polygon, *SIAM J. Discrete Math.* 11 (1998), 135–156. [doi:10.1137/S0895480195281246](https://doi.org/10.1137/S0895480195281246), [arXiv:math/9508209](https://arxiv.org/abs/math/9508209)（arXiv 版では、出版版の公式の誤植が訂正されている）
2. J. F. Rigby, Multiple intersections of diagonals of regular polygons, and related topics, *Geom. Dedicata* 9 (1980), 207–238. [doi:10.1007/BF00147438](https://doi.org/10.1007/BF00147438)
3. A. Sidorenko, [Explicit formulas for odd-indexed terms in A344899, A146212, and A344857](https://oeis.org/A344857/a344857.txt), attachment to OEIS, 2021.
4. P. Ryckelynck and L. Smoch, Simuorb: a new method for generating and describing the intersection points of clique-arrangements, 2025. [arXiv:2509.25234](https://arxiv.org/abs/2509.25234)
5. The On-Line Encyclopedia of Integer Sequences: [A006561](https://oeis.org/A006561)（内部の交点）, [A007678](https://oeis.org/A007678)（多角形の内部の領域）, [A146212](https://oeis.org/A146212)（すべての交点）, [A344899](https://oeis.org/A344899)（有界な辺）, [A344857](https://oeis.org/A344857)（有界な領域）


## 論文 X・XI — 正多角形から正多胞体へ

同じ正規化半径 $\phi^{-1},\phi$ に対し、正30角形の7重点、600胞体の1つの Coxeter 軌道の3重点、600胞体全体の13重点、120胞体の33重点が対応する。論文 X では中心を通る多角形断面から重複度を合成する。600胞体では6枚の正10角形が直径を共有するので $m=1+6(3-1)=13$。論文 XI では、指定した実係数体に属する媒介変数を持つ交点が Coxeter 平面射影で保存されるための条件を証明する。

3次元以上の全凸正多胞体の正規化二乗半径は $\mathbb Q\cap[0,1)$ とそれ以外の428種から成り、最大値は $88+39\sqrt5$。2次元も含めた内部非中心点・外部点・外部対角線交点の最良重複度は35、33、29で、いずれも120胞体が達成する。階数3以上の全既約有限実反射群の正規化全根配置では二乗半径は53種に尽きる。

数学的証明と厳密有限計算によるプレプリントである。Leanでは幾何学的共点・有限体の分離・計数の基礎補題を検証済み。各主張の証明形式は[主張一覧](CLAIMS.md)に示す。独立した人間の査読は今後の課題である。

[正30角形の7重点と係数付き3重点の図](papers/11-cyclotomic-intersections/figures/sevenfold-lift.pdf) · [再現手順](docs/reproduction.md)

## ライセンス

Lean のコードとスクリプトは [Apache License 2.0](LICENSE)、論文・図・文書は [CC BY 4.0](LICENSE-CC-BY-4.0) とする。
