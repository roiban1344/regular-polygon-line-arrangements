# Lines through the vertices of a regular polygon

[日本語](README.ja.md)

**Paper I** · [English PDF](papers/01-even-polygons/en/even-polygons-en.pdf) · [日本語 PDF](papers/01-even-polygons/ja/even-polygons-ja.pdf) · [Released versions](../../releases)

<p align="center">
<img src="figures/arrangement-12.png" width="480" alt="The lines through all pairs of vertices of the regular 12-gon, with their intersection points coloured by the number of lines through them">
</p>

Take a regular $n$-gon and draw the whole line through every pair of its vertices. How many points are there where two or more of these lines meet?

Inside the polygon, this is a classical question about diagonals. Poonen and Rubinstein answered it in 1998. This repository counts the points in the whole plane, including the points outside the polygon where extended sides and diagonals meet.

The figure shows the case $n=12$. Grey points lie on two lines, and coloured points lie on three or more. The centre lies on all six diameters.

## The question

The $n$ vertices determine $\binom n2$ lines. We call a point of the plane an *intersection point* if it lies on at least two of these lines. Points at infinity are not counted, so parallel lines do not meet. The intersection points are of three kinds:

- the $n$ vertices;
- the points inside the circumscribed circle, $I(n)$ in number;
- the points outside the circle, $X(n)$ in number.

The total number is therefore $V(n)=n+I(n)+X(n)$. For small $n$ the numbers are as follows.

| $n$ | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 |
|---|---|---|---|---|---|---|---|---|---|---|
| $V(n)$ | 3 | 5 | 15 | 37 | 91 | 145 | 333 | 471 | 891 | 901 |
| $I(n)$ | 0 | 1 | 5 | 13 | 35 | 49 | 126 | 161 | 330 | 301 |
| $X(n)$ | 0 | 0 | 5 | 18 | 49 | 88 | 198 | 300 | 550 | 588 |

Two lines meet at a point other than a vertex unless they share a vertex or are parallel. For $n=11$ there are $880$ such pairs of lines. No three of the lines pass through one point (see below), so $V(11)=11+880=891$. For $n=12$ there are $1335$ such pairs. However, they meet in only $889$ points, because many points lie on three or more lines. Hence $V(12)=12+889=901$.

For even $n$, the hard part is to count these coincidences. As the formulas below show, the answer depends on which of $2, 4, 6, 12, 18, 24, 30, 42, 60, 84, 90, 120, 210$ divide $n$.

## What was known

Throughout, $\delta_m=1$ if $m\mid n$ and $\delta_m=0$ otherwise.

### Odd $n$

Rigby [2] showed that for odd $n$ no three of the lines pass through one point, except at the vertices. Hence every intersection point other than a vertex comes from exactly one pair of lines. Counting these pairs gives

```math
V(n)=\frac{n(n^3-7n^2+15n-1)}{8},\qquad I(n)=\binom n4,\qquad X(n)=\frac{n(n-1)(n-3)(2n-7)}{24}.
```

The numbers of bounded edges and bounded regions of the arrangement follow in the same way. Sidorenko [3] gave these formulas:

```math
E(n)=\frac{n(n-1)(n^2-6n+11)}{4},\qquad F(n)=\frac{(n-1)^2(n^2-5n+8)}{8}.
```

The sequences $V(n)$, $E(n)$ and $F(n)$ are [A146212](https://oeis.org/A146212), [A344899](https://oeis.org/A344899) and [A344857](https://oeis.org/A344857) in OEIS.

<p align="center">
<img src="figures/arrangement-11.png" width="380" alt="The complete line arrangement of the regular 11-gon: every intersection point lies on exactly two lines">
</p>

### Points inside the circle

Poonen and Rubinstein [1] counted the intersection points of the diagonals for every $n$, including the centre ([A006561](https://oeis.org/A006561)). Their formula covers odd and even $n$ at once:

```math
\begin{aligned}
I(n)={}&\binom n4-\frac{5n^3-45n^2+70n-24}{24}\,\delta_2-\frac{3n}{2}\,\delta_4-\frac{45n^2-262n}{6}\,\delta_6\\
&+42n\,\delta_{12}+60n\,\delta_{18}+35n\,\delta_{24}-38n\,\delta_{30}-82n\,\delta_{42}\\
&-330n\,\delta_{60}-144n\,\delta_{84}-96n\,\delta_{90}-144n\,\delta_{120}-96n\,\delta_{210}.
\end{aligned}
```

They also counted the regions into which the diagonals cut the polygon ([A007678](https://oeis.org/A007678)), and the interior points on exactly $k$ diagonals for each $k$.

The key step of their proof is algebraic. Three diagonals pass through one point exactly when a certain sum of twelve roots of unity vanishes. Poonen and Rubinstein classified all such sums. As a consequence, at most seven diagonals pass through a point other than the centre.

### Even $n$, the whole plane

For even $n$, the number of points outside the circle was not known. Ryckelynck and Smoch [4] mention this case as open.

## Results of this repository

### Paper I: the formulas for even $n$

Paper I gives $V(n)$ for even $n$. Together with the formula for odd $n$, it can be written in the same form as the formula of Poonen and Rubinstein. For every $n\ge3$,

```math
\begin{aligned}
V(n)={}&\frac{n(n^3-7n^2+15n-1)}{8}-\frac{14n^3-141n^2+229n-24}{24}\,\delta_2\\
&-5n\,\delta_4-\frac{4n(15n-86)}{3}\,\delta_6+116n\,\delta_{12}+168n\,\delta_{18}+103n\,\delta_{24}\\
&-78n\,\delta_{30}-186n\,\delta_{42}-876n\,\delta_{60}-384n\,\delta_{84}\\
&-240n\,\delta_{90}-384n\,\delta_{120}-240n\,\delta_{210}.
\end{aligned}
```

Likewise, the number of points outside the circle is

```math
\begin{aligned}
X(n)={}&\frac{n(n-1)(n-3)(2n-7)}{24}-\frac{n(3n^2-32n+53)}{8}\,\delta_2\\
&-\frac{7n}{2}\,\delta_4+n\Bigl(71-\frac{25n}{2}\Bigr)\delta_6+74n\,\delta_{12}+108n\,\delta_{18}+68n\,\delta_{24}\\
&-40n\,\delta_{30}-104n\,\delta_{42}-546n\,\delta_{60}-240n\,\delta_{84}\\
&-144n\,\delta_{90}-240n\,\delta_{120}-144n\,\delta_{210}.
\end{aligned}
```

Paper I also counts the points outside the circle on exactly $k$ lines for each $k$, and the bounded edges and bounded regions of the arrangement.

### Inside and outside the circle

Outside the circle, at most seven lines pass through a point. Moreover, seven lines meet at a point exactly when $30\mid n$. This bound is the same as the bound of Poonen and Rubinstein for the points inside the circle.

The agreement goes further than the bound. Let $n\ge8$ be even, $n\ne12$. Then the largest number of lines through a point is the same inside the circle (apart from the centre) and outside:

- $3$ if $6\nmid n$;
- $5$ if $6\mid n$ but $30\nmid n$;
- $7$ if $30\mid n$.

For $n=12$, it is $4$ on both sides. (The statement for the outside is in Paper I; the statement for the inside follows from the counts of Poonen and Rubinstein.) Even the numbers of such points can agree. For $n=30$, the points are distributed as follows.

| Lines through the point | 3 | 4 | 5 | 6 | 7 |
|---|---|---|---|---|---|
| Points inside the circle (not the centre) | 2250 | 420 | 180 | 120 | 30 |
| Points outside the circle | 4350 | 780 | 240 | 120 | 30 |

<p align="center">
<img src="figures/arrangement-30.png" width="480" alt="The points of the 30-gon where three or more lines meet, coloured by the number of lines">
</p>

The figure shows these points for $n=30$, coloured by the number of lines.

### Paper II: why inside and outside agree

Paper II (in preparation) explains this agreement. Relabel the vertices by $k\mapsto uk$, where $u$ is an integer coprime to $n$. Then lines that pass through a common point still do so after the relabelling. However, the common point may move from inside the circle to outside. In the figure below, five lines pass through a point inside the $18$-gon (left). After the relabelling $k\mapsto 5k$, the same five lines pass through a point outside the circle (right).

<p align="center">
<img src="figures/galois-18.png" width="640" alt="Five lines through a point inside the regular 18-gon, and the same five lines through a point outside the circle after relabelling the vertices by k to 5k">
</p>

### The papers

| Paper | Main statement | Sources |
|---|---|---|
| I | For even $n$: the number of intersection points, the number of points outside the circle on exactly $k$ lines, and the numbers of bounded edges and regions | PDF: [English](papers/01-even-polygons/en/even-polygons-en.pdf), [日本語](papers/01-even-polygons/ja/even-polygons-ja.pdf); TeX: [English](papers/01-even-polygons/en/even-polygons-en.tex), [日本語](papers/01-even-polygons/ja/even-polygons-ja.tex) |
| II | Galois conjugation of multiple points; points that stay inside the circle under every conjugation | in preparation |

## How the results are checked

[CLAIMS.md](CLAIMS.md) lists every claim with its status: proved by hand, computer-assisted, formalized in Lean, or checked numerically. The results of Paper I are checked in three independent ways.

**1. An exact computation (`proof/`).** The proof of Paper I contains computational steps. The script `proof/run.py` carries them out in exact rational arithmetic, using the Python standard library only. It does the following:

- it rebuilds Table 1 of Poonen and Rubinstein and the $118$ families of solutions;
- it builds the open polytopes for $3$ to $8$ lines (the sets of arcs of concurrent lines, see Paper I) and their Ehrhart quasi-polynomials;
- it compares the result with the formulas on every residue class modulo $2520$.

**2. An enumeration (`verify/`).** These scripts enumerate the intersection points exactly, without the classification used in the proof. They then compare the counts with the formulas and with OEIS.

**3. A formalization in Lean 4 with Mathlib (`lean/`).** The following results are formalized.

- **From geometry to algebra.** Whether several lines pass through one point is a polynomial condition at a root of unity. As a consequence, relabelling the vertices by $k\mapsto uk$ keeps every incidence (`PolygonLines.common_point_iff_relabel`).
- **Vanishing sums of roots of unity.** These are the results used by Poonen and Rubinstein and by Paper I: Mann's theorem (`PolygonLines.mann`), Lemmas 2–4 and Table 1 of Poonen and Rubinstein (`PolygonLines.table107`, `PolygonLines.conj_decomp`), and the $118$ families of Paper I (`PolygonLines.cos_sum_eq_zero_iff`). The case that Poonen and Rubinstein checked with Mathematica is checked by the Lean kernel.
- **The counts outside the circle.** For every even $n\ge4$, $X(n)$ and the numbers of points on exactly $k$ lines are given by the formulas of Paper I. In particular, no $8$ lines meet outside the circle. The statement, with the formulas written as in the paper, is `PolygonLines.ExteriorStatement`. Its proof is `PolygonLines.exteriorStatement`.
- **The main statement.** The formula for $V(n)$ with even $n$ (`PolygonLines.MainStatement`) is proved with the interior count $I(n)$ of Poonen and Rubinstein as a hypothesis (`PolygonLines.mainStatement_of_PR`).

Two parts are not formalized: the interior count $I(n)$ itself, and the numbers of edges and regions.

The proof of the counts outside the circle follows Paper I. The lines through a point outside the circle meet the circle in nested order. Therefore, the sets of lines through a common point correspond to the lattice points of finitely many rational polytopes. On each residue class $n=2520t+\rho$, the number of these lattice points is a polynomial in $t$. The polytopes, the certificates of their properties and the counts are written as data in Lean files. The Lean kernel checks them (`decide +kernel`; `native_decide` is not used).

## Running the checks

```sh
python3 verify/run_all.py          # standard library only, under a minute
python3 verify/run_all.py --long   # also n = 420 and 840 (about 10 minutes)
python3 proof/run.py               # standard library only, about 15 minutes, 1.6 GB of memory
```

The Lean formalization has two targets. The default target contains the general theorems. The target `Full` adds the kernel checks of the data and the final theorems. Building `Full` takes about 11 hours on one core, and each file builds within 6 GB of memory.

```sh
cd lean
lake exe cache get              # download the compiled Mathlib
lake build                      # the default target
lake env lean Check.lean        # its statements and axioms
lake build Full
lake env lean CheckFull.lean    # the final theorems and their axioms
```

## Repository layout

| Path | Contents |
|---|---|
| `papers/` | LaTeX sources, one directory per paper and language |
| `verify/` | Checks of the claims by exact enumeration, with the Python standard library |
| `proof/` | The computational steps of the proof of Paper I |
| `lean/` | Lean 4 formalization |
| `figures/`, `scripts/figures.py` | Figures and the script that draws them (needs numpy and matplotlib) |
| `data/oeis/` | OEIS b-files used by `verify/` |

The PDFs in the repository are release snapshots. `scripts/build-papers.sh` builds the PDFs from the current sources with the TeX Live image used in [CI](.github/workflows/ci.yml).

## References

1. B. Poonen and M. Rubinstein, The number of intersection points made by the diagonals of a regular polygon, *SIAM J. Discrete Math.* 11 (1998), 135–156. [doi:10.1137/S0895480195281246](https://doi.org/10.1137/S0895480195281246), [arXiv:math/9508209](https://arxiv.org/abs/math/9508209) (the arXiv version corrects a typo in the published formulas).
2. J. F. Rigby, Multiple intersections of diagonals of regular polygons, and related topics, *Geom. Dedicata* 9 (1980), 207–238. [doi:10.1007/BF00147438](https://doi.org/10.1007/BF00147438)
3. A. Sidorenko, [Explicit formulas for odd-indexed terms in A344899, A146212, and A344857](https://oeis.org/A344857/a344857.txt), attachment to OEIS, 2021.
4. P. Ryckelynck and L. Smoch, Simuorb: a new method for generating and describing the intersection points of clique-arrangements, 2025. [arXiv:2509.25234](https://arxiv.org/abs/2509.25234)
5. The On-Line Encyclopedia of Integer Sequences: [A006561](https://oeis.org/A006561) (interior points), [A007678](https://oeis.org/A007678) (regions inside the polygon), [A146212](https://oeis.org/A146212) (all intersection points), [A344899](https://oeis.org/A344899) (bounded edges), [A344857](https://oeis.org/A344857) (bounded regions).

## License

The Lean code and the scripts are licensed under the [Apache License 2.0](LICENSE).
The papers, the figures and the documents are licensed under [CC BY 4.0](LICENSE-CC-BY-4.0).
