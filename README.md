# Lines through the vertices of a regular polygon

[日本語](README.ja.md)

*Work in progress; not yet released.*

Draw the line through every pair of vertices of a regular $n$-gon. This repository collects papers on the points where these lines meet, inside and outside the polygon, each with scripts that check its claims and a Lean 4 formalization of some of its steps.

| Paper | Main statement | Sources |
|---|---|---|
| I | For even $n$: the number of intersection points (OEIS A146212), the number of points outside the circle met by exactly $k$ lines, and the numbers of bounded edges and regions (A344899, A344857) | [English](papers/01-even-polygons/en/even-polygons-en.tex), [日本語](papers/01-even-polygons/ja/even-polygons-ja.tex) |
| II | Galois conjugation of multiple points; points that stay inside the circle under every conjugation | in preparation |

For example, for even $n\ge4$ the number of intersection points is

$$V(n)=\tfrac{1}{24}(3n^4-35n^3+186n^2-232n+24)-5n\delta_4-\tfrac{4n(15n-86)}{3}\delta_6+116n\delta_{12}+168n\delta_{18}+103n\delta_{24}-78n\delta_{30}-186n\delta_{42}-876n\delta_{60}-384n\delta_{84}-240n\delta_{90}-384n\delta_{120}-240n\delta_{210},$$

where $\delta_m=1$ if $m\mid n$ and $0$ otherwise. At most seven lines meet outside the circle, and seven do exactly when $30\mid n$.

The status of every claim (proved by hand, computer-assisted, formalized, or checked numerically) is listed in [CLAIMS.md](CLAIMS.md).

## Checking

```sh
python3 verify/run_all.py          # standard library only, under a minute
python3 verify/run_all.py --long   # also n = 420 and 840 (about 10 minutes)
```

`verify/` enumerates the intersection points exactly, without the classification used in the proof, and compares the counts with the formulas and with OEIS.

```sh
python3 proof/run.py               # standard library only, about 12 minutes, 1.6 GB of memory
```

`proof/` carries out the computer-assisted steps of the proof of Paper I in exact rational arithmetic: it rebuilds Table 1 of Poonen and Rubinstein, the 118 families of solutions, the pieces for 3 to 8 lines, and the Ehrhart quasi-polynomials, and compares the result with the formulas on every residue class.

```sh
cd lean
lake exe cache get   # download the compiled Mathlib
lake build
lake env lean Check.lean
```

`lean/` formalizes the step from geometry to algebra: a point $z$ lies on the line through points $a\ne b$ of the unit circle if and only if $z+ab\bar z=a+b$, and whether several lines pass through one point is a polynomial condition at a primitive root of unity. As a consequence, relabelling the vertices by $k\mapsto uk$ with $u$ coprime to $n$ preserves which lines pass through a common point (`PolygonLines.common_point_iff_relabel`). The first step towards formalizing the classification of vanishing sums of roots of unity used in the proof is also formalized: if a prime $p$ does not divide $N$ and $\sum_{i<p}a_i\zeta_p^i=0$ with $a_i\in\mathbb{Q}(\zeta_N)$, then all $a_i$ are equal (`PolygonLines.coeff_eq_of_sum_eq_zero`). From it follows Mann's theorem (Lemma 1 of Poonen and Rubinstein): if $\sum_{i\in S}c_iz_i=0$ with rational $c_i$ and roots of unity $z_i$, and no proper nonempty subsum vanishes, then all $z_i^m$ are equal for a squarefree $m$ whose prime factors are at most the number of terms (`PolygonLines.mann`). Neither proof uses degrees of field extensions; the only input from field theory is that the minimal polynomial of a primitive root of unity is the cyclotomic polynomial. Lemmas 2 and 3 of Poonen and Rubinstein, the steps of their classification of minimal relations of weight at most $12$ (Table 1), are formalized as `PolygonLines.minimal_two_p` and `PolygonLines.structure_of_minimal`; and so is the classification itself, in the structural form of Theorem 3: every minimal relation of weight at most $12$ is obtained by repeated use of their construction $(R_p:T_1,\dots,T_j)$ (`PolygonLines.table1`). From this form, Table 1 is derived as an explicit list: every minimal relation of weight at most $12$ is a rotation of one of $107$ listed relations (`PolygonLines.table107`). Lemma 4 of Poonen and Rubinstein, that a relation of weight at most $12$ stable under complex conjugation splits into minimal relations that are stable or come in conjugate pairs, is `PolygonLines.conj_decomp`. Together they give the classification of Section 4 of Paper I: for rational $\alpha_1,\dots,\alpha_6$, $\sum_r\cos\pi\alpha_r=0$ if and only if the six values $\cos\pi\alpha_r$ are those of a member of one of $118$ families (`PolygonLines.cos_sum_eq_zero_iff`). The finite case distinctions in these proofs, including the one that Poonen and Rubinstein checked with Mathematica, are computations checked by the Lean kernel (`decide +kernel`; `native_decide` is not used). `Check.lean` prints the statements and their axioms. The main statement of Paper I is written as `PolygonLines.MainStatement`.

The counts of Paper I outside the circle are formalized as well. For every even $n\ge 4$, the number of intersection points outside the circle, and the number of those on exactly $k$ lines ($2\le k\le 7$), equal the formulas of Paper I; with the formulas written as in the paper, this is `PolygonLines.exteriorStatement`; no $8$ lines meet outside the circle (`PolygonLines.FL.card_Lset_ge8`). With the count of the intersection points inside the circle by Poonen and Rubinstein as a hypothesis, the main statement follows (`PolygonLines.mainStatement_of_PR`). The proof follows Sections 5–7 of Paper I. The lines through a point outside the circle form a nested list. The concurrent nested lists of $j$ lines are the lattice points of a union of flats, built step by step from those of $3$ lines. The number of lattice points of each flat is a closed formula in $n$, which is a polynomial in $t$ on each residue class $n=2520t+\rho$; so it suffices to compare with the formulas at five values of $t$ for every even $\rho$. All the data (the flats, their intersections, the Möbius coefficients of the unions, the certificates of emptiness, the parametrizations of the lattice points) are produced by Python scripts and checked by the Lean kernel.

```sh
lake build Full                # about 11 hours on one core, each file under a 6 GB memory limit
lake env lean CheckFull.lean
```

The default target `PolygonLines` contains the general theorems; the target `Full` adds the kernel checks of the data and the final theorems, and `CheckFull.lean` prints their statements and axioms.

## Repository layout

| Path | Contents |
|---|---|
| `papers/` | LaTeX sources, one directory per paper and language |
| `verify/` | Checks of the claims with the Python standard library |
| `proof/` | The computer-assisted steps of the proof of Paper I |
| `lean/` | Lean 4 formalization |
| `figures/`, `scripts/figures.py` | Figures and the script that draws them (needs numpy and matplotlib) |
| `data/oeis/` | OEIS b-files used by `verify/` |

`scripts/build-papers.sh` builds the PDFs with the TeX Live image used in [CI](.github/workflows/ci.yml).

## License

The Lean code and the scripts are licensed under the [Apache License 2.0](LICENSE).
The papers, the figures and the documents are licensed under [CC BY 4.0](LICENSE-CC-BY-4.0).
