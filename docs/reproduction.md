# Reproducing Paper I / 論文 I の再現

[English paper](../papers/01-even-polygons/en/even-polygons-en.pdf) · [日本語論文](../papers/01-even-polygons/ja/even-polygons-ja.pdf) · [Claim index](../CLAIMS.md)

## From geometry to the formulas / 証明の流れ

| Paper | Mathematical step / 内容 | Implementation |
|---|---|---|
| §2 | Line equations, concurrency, cyclotomic criterion / 直線の方程式・共点条件 | [arrangement.py](../verify/arrangement.py), [Concurrent.lean](../lean/PolygonLines/Concurrent.lean), [Sines.lean](../lean/PolygonLines/Sines.lean) |
| §3 | Binomial inversion and Euler's formula / 二項反転・オイラーの公式 | [InclExcl.lean](../lean/PolygonLines/InclExcl.lean), Paper I |
| §4 | 107 minimal relations, 118 families / 極小関係式・解の族 | [relations.py](../proof/relations.py), [families.py](../proof/families.py), [Table107.lean](../lean/PolygonLines/Table107.lean), [Families.lean](../lean/PolygonLines/Families.lean) |
| §5 | Nested order and the factor $n/2$ / 入れ子構造・回転による計数 | [Nested.lean](../lean/PolygonLines/Nested.lean), [Count.lean](../lean/PolygonLines/Count.lean) |
| §6 | Rational polytopes of concurrent lists / 共点な列の有理多面体 | [pieces.py](../proof/pieces.py), [Search3Thm.lean](../lean/PolygonLines/Search3Thm.lean), [Step.lean](../lean/PolygonLines/Step.lean) |
| §7 | Ehrhart quasi-polynomials and Möbius inversion / Ehrhart 準多項式・Möbius 反転 | [polytopes.py](../proof/polytopes.py), [run.py](../proof/run.py) |
| §8 | Closed formulas / 公式 | [formulas.py](../verify/formulas.py), [ExteriorProof.lean](../lean/PolygonLines/ExteriorProof.lean), [MainProof.lean](../lean/PolygonLines/MainProof.lean) |

Appendix B of the papers gives a more detailed correspondence between theorem names and Lean declarations. In particular, the formal exterior count is unconditional. The formal total count assumes the known interior count. Euler's formula and the resulting edge and region counts are derived in the paper.

論文の付録 B には Lean の定理名との詳細な対応が示されている。円外の公式は無条件で形式化され、全交点数の形式化には既知の内部の公式が仮定として用いられている。有界辺数・有界領域数は論文中のオイラーの公式による導出で与えられる。

## Verification by enumeration / 列挙による照合

```sh
python3 verify/run_all.py
python3 verify/run_all.py --long
```

The standard-library verifier compares the formulas with OEIS and with direct enumeration of the arrangement for every even $4\le n\le120$ and for $n=168,180,210$. The longer run also checks $n=420,840$. Approximate point locations are used to group candidates, and the exact cyclotomic test decides concurrency within each group. The enumeration provides a separate finite-range check. All-$n$ guarantees come from the polytope proof and Lean formalization.

Python 標準ライブラリのみで実行できる。OEIS の値と、偶数 $4\le n\le120$ および $n=168,180,210$ の直線配置の列挙結果とを照合する。長時間版では $n=420,840$ が追加される。候補点の近傍への振り分けに浮動小数点演算を用い、各候補群の共点性を円分多項式によって厳密に判定する。全ての $n$ に対する証明は、多面体の計数と Lean の形式化で与えられる。

## Exact computational proof / 計算機援用証明

```sh
python3 proof/run.py
```

The script reconstructs the minimal relations, enumerates the solution families, computes the polytopes and their intersection closures, and checks $L_j$, $X$ and $x_k$ on every relevant residue class. Interpolation is exact because the degree bound and period are supplied by Ehrhart theory. The run uses the Python standard library, with an expected duration of about 15 minutes and memory usage of about 1.6 GB.

極小関係式、解の族、開多面体およびその共通部分を順に構成し、準多項式 $L_j$ と公式 $X,x_k$ を各剰余類に対して照合する。Ehrhart 理論によって次数の上界と周期が与えられるため、補間には厳密な根拠がある。Python 標準ライブラリのみを使用し、実行時間の目安は約15分、メモリ使用量は約1.6 GBである。

## Lean 4 / Mathlib

The toolchain is pinned in [lean-toolchain](../lean/lean-toolchain), and Mathlib dependencies are pinned in [lake-manifest.json](../lean/lake-manifest.json).

Lean および Mathlib のバージョンは、上記のファイルにより固定されている。

```sh
cd lean
lake exe cache get
LEAN_NUM_THREADS=1 lake build
lake env lean Check.lean
LEAN_NUM_THREADS=1 lake build Full
lake env lean CheckFull.lean
```

The default target covers general theorems and the three-line classification. `Full` checks the larger certificate tables and the final formulas in the Lean kernel; a single-core build has previously taken about 11 hours, with a peak of less than 6 GB per file. The check files print the statements and their axioms. The final declarations use the standard axioms `propext`, `Classical.choice` and `Quot.sound`.

既定のターゲットには一般の定理と3本の場合の分類が含まれる。`Full` ではさらに大規模な証明書と最終公式が Lean のカーネルにより検査される。実行時間の目安は1コアで約11時間、ファイルごとのメモリ使用量は6 GB未満である。二つの Check ファイルでは定理の文と依存公理が表示される。

## Data, figures and PDFs / データ・図・PDF

```sh
python3 scripts/count_table.py
python3 scripts/figures.py              # NumPy and Matplotlib
python3 scripts/explanatory_figures.py  # NumPy and Matplotlib
python3 scripts/platonic_figures.py     # NumPy and Matplotlib
python3 scripts/fermat_figures.py       # NumPy and Matplotlib
python3 verify/binary_polyhedra.py      # Paper III catalogue
python3 verify/moment_examples.py      # Paper III sharp examples
scripts/build-papers.sh                 # Docker / LuaLaTeX
```

[Data dictionary](../data/README.md) describes the CSV columns and their provenance. The figures for Papers I–IV are reproduced by the scripts above. The explanatory geometry figures check their illustrated incidences with the exact concurrency criterion before plotting. The committed PDFs correspond to their accompanying TeX sources at the revision in which they were built; the [CI workflow](../.github/workflows/ci.yml) also builds the current sources and publishes the resulting PDFs as build artifacts.

[データ説明](../data/README.md)に CSV の列の意味と生成方法を記載した。図は上記のスクリプトで再生成でき、説明用の幾何図では描画前に共点条件が厳密に検査される。PDF は対応する TeX ソースから組版されたものであり、[CI](../.github/workflows/ci.yml) でも現在のソースが組版される。

## Paper IV and the interior proof in Paper I / 論文 IV と論文 I の内部公式

```sh
python3 -m pip install python-flint==0.8.0
python3 verify/triangle_orbits.py --max-denominator 180
python3 verify/fermat_exterior.py
python3 proof/interior_direct.py
```

The Fermat-surface classification uses Aoki's primitive denominator bound and the exact enumeration of angle data. The cyclotomic polynomial norm and concurrence checks use python-flint. The direct interior proof takes the three-chord classification of Poonen and Rubinstein as its input and uses the Python standard library. The CSV files are compared against regenerated outputs in CI.

論文 IV の散発型の分母上限には青木の定理を用いる。多項式のノルムおよび共点性は python-flint による厳密演算で確認する。論文 I の内部公式の直接計数では Poonen–Rubinstein の三弦配置の分類を入力とし、Python 標準ライブラリのみを使用する。CI では再生成した CSV と収録された表の一致を確認する。

## Paper VI / 論文 VI

```sh
python3 verify/hodge_matchings.py --widths-output /tmp/hodge-width-distribution.csv --characters-output /tmp/fermat-hodge-walk-counts.csv
diff -u data/hodge-width-distribution.csv /tmp/hodge-width-distribution.csv
diff -u data/fermat-hodge-walk-counts.csv /tmp/fermat-hodge-walk-counts.csv
python3 verify/separated_chords.py
python3 scripts/hodge_figures.py  # NumPy and Matplotlib
```

The rank-seven exclusion uses the complete rank-two Aoki–Shioda catalogue of Paper IV and solves the affine endpoint coincidence equations over the rationals. Its finite range is thus derived from the classification theorem. The sharp rank-six witness is checked directly in every conjugate. Both verifiers use the Python standard library. The CSV files and the finite proof are checked in CI.

階数7の排除は論文 IV の完全目録から有理一次関数の一致条件を解いて得た有限問題であり、分母の探索上限を仮定していない。階数6の達成例は全共役で直接照合する。検証コードは Python 標準ライブラリのみで実行できる。

## Paper VII: complete separation classification / 論文 VII の全共役分離配置の完全分類

### Ranks five and six / 階数5・6

```sh
python3 verify/costas_separation.py --output /tmp/separated-rank-six-types.csv
python3 verify/rank_five_separation.py --output /tmp/separated-rank-five-types.csv
python3 scripts/costas_surface_figures.py  # NumPy and Matplotlib
```

The rank-five and rank-six enumerations use the rank-two catalogue and the generic maximum equivalence class containing a diameter. The rank-five finite reduction additionally solves affine congruences, and the verifier checks that the denominator-42 types are exactly the deletions from rank six. CI compares both CSV tables.

階数5・6の配置の列挙は論文 IV の弦対の完全分類に基づく。階数5の有限域への還元には一次合同式を用いる。分母42の配置が階数6の配置から各色1点を除いたものに一致することも検証する。

### Lower ranks and extensions / 低階数と拡張

```sh
python3 verify/lower_rank_separation.py --output-dir /tmp/lower-rank-types --check-polygons 10 12 15 21 24 30 42 60
python3 scripts/lower_rank_figures.py  # NumPy and Matplotlib
```

The lower-rank verifier exhausts the possible affine endpoint selections, solves their congruences over the rationals, reduces the remaining configurations to the 479 special chord lengths, and checks every finite representative in all conjugates. It separately computes extension profiles using the higher-rank catalogues. The optional `--check-polygons` degrees are verified independently using the circular gaps of each conjugate. CI compares the three generated CSV files with the committed catalogues.

階数3・4について一次関数の端点の選び方を尽くし、合同式を有理数で解いて残る配置を479個の弦長に還元する。有限型について全共役で直接照合する。さらに高階の目録から拡張数を計算する。`--check-polygons` で指定した次数について、各共役の円弧の隙間を用いた独立な列挙でも検証する。

### Unequal sizes / 二色の点数が異なる場合

```sh
python3 verify/asymmetric_separation.py --output-dir /tmp/asymmetric-types --check-polygons
```

The verifier completes the larger colour by intersecting arc-membership classes, using the balanced catalogues generated above. For a smaller colour of size two, it computes the generic degree-dependent class counts and exact least-common-denominator subset corrections at the special lengths. The optional independent checks count unequal configurations directly from the common circular gaps at selected polygon sizes through 360.

点数の多い側を弧所属の同値類の共通部分から補完する。少ない側が2点の場合には、一般型の類の個数と特殊弦長における部分集合の最小分母別の寄与を厳密に計算する。正360角形までのいくつかの次数では、円弧の隙間による独立な計数も行う。

## Paper VIII: surface generation / 論文 VIII の曲面指標による生成

```sh
python3 -m pip install python-flint==0.8.0
python3 verify/surface_generation.py --coefficients-output /tmp/surface-coefficients.csv --ranks-output /tmp/surface-ranks.csv
python3 verify/hodge_length_obstructions.py
python3 scripts/costas_surface_figures.py  # NumPy and Matplotlib
```

The surface generation computation uses exact integer ranks, Smith normal forms and finite divisor Möbius inversion. The representation-theoretic reduction of Paper VIII justifies the finite support for all degrees. Short length obstructions are verified by an exact encoding of conjugate profiles. CI compares both generated tables with the committed CSV files.

曲面指標の階数計算は厳密な整数行列の階数・Smith 標準形・有限な約数メビウス反転を用いる。符号商の分解による有限域への還元は論文 VIII に証明した。

## Papers X and XI / 論文 X・XI

The independent exact enumerations and certificate comparisons for the root and regular polytope catalogues, the field-restricted polygon counts, the finite 420-grid chord-ratio certificate, the 54-subfield moment identities and the sevenfold supplement are available under `verify/`. The complete reproducible run uses standard Python, SymPy, python-flint, NumPy, Matplotlib and a C++17 compiler and writes into a fresh temporary directory.

根系・正多胞体の全軌道計数、係数体付き正多角形の計数、法420の有限体証明、54部分体の重複度公式および7重点の補足を `verify/` に収録した。全実行では一時ディレクトリにCSVを生成し、配布データと比較する。

```sh
python3 -m pip install sympy==1.14.0 python-flint==0.8.0 numpy matplotlib
scripts/reproduce-root-cyclotomic.sh all
# Or select a family: root / cyclotomic
```

For lightweight checks, use the following commands (Python standard library). The section check compares the normalized 53-root spectrum, the 428 additional regular-polytope radii, the extremal 120-cell sections, and the polygon/Coxeter-orbit multiplicities.

以下は標準Pythonのみで実行できる比較・検証である。既存軌道の根半径53種、正多胞体の追加半径428種、120胞体の極値断面、係数体付きの重複度分布を照合する。

```sh
python3 papers/10-root-polytope-intersections/certificates/verify_scope.py
python3 verify/squared_chord_ratio_proof.py
python3 verify/general_coefficient_field_moments.py
python3 verify/coprime_cyclotomic_formulas.py
python3 verify/twisted_cyclotomic_formula.py
```

The following commands check the independent Lean library in the pinned Mathlib environment. The 8 generated row modules contain witnesses whose equalities and distinctness are verified by the kernel. They can be regenerated with `python3 scripts/generate_chord_certificate.py`.

独立したLeanライブラリの実行手順。8個の有限証明書の値と相異性をカーネルで検証する。

```sh
cd lean
LEAN_NUM_THREADS=1 lake build RootCyclotomic
lake env lean CheckRootCyclotomic.lean
```

Figures and tables (from the repository root) / 図表の再生成（リポジトリ直下から）

```sh
python3 scripts/root_cyclotomic_figures.py
python3 scripts/root_cyclotomic_tables.py
python3 verify/coxeter_intersection_figures.py
python3 papers/10-root-polytope-intersections/certificates/plot_icosahedron.py
scripts/build-papers.sh papers/10-root-polytope-intersections/{en,ja} papers/11-cyclotomic-intersections/{en,ja}
```

The [claim index](../CLAIMS.md) identifies the symbolic proofs, finite computations and checked Lean lemmas separately. / [主張一覧](../CLAIMS.md) に証明、有限計算および形式化した補題を示す。

## Papers XII and XIII

See [Paper XII](../papers/12-cyclotomic-weil-numbers/README.md) and [Paper XIII](../papers/13-fermat-picard/README.md) for data, reproduction and the scope of the Lean proofs.

## Paper XV

See [the paper and reproducible certificates](../papers/15-elementary-polygon-intersections/README.md).
