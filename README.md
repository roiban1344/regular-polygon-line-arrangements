# Lines through the vertices of a regular polygon

[日本語](README.ja.md)

*Work in progress; not yet released.*

<p align="center">
<img src="figures/arrangement-12.png" width="480" alt="The lines through all pairs of vertices of the regular 12-gon, with their intersection points coloured by the number of lines through them">
</p>

Take a regular $n$-gon and draw the whole line through every pair of its vertices. How many points are there where two or more of these lines meet?

Inside the polygon this is a classical question about diagonals, answered by Poonen and Rubinstein in 1998. This repository counts the points in the whole plane, including those outside the polygon where the extended sides and diagonals meet. For odd $n$ the answer is a single polynomial in $n$. For even $n$ the lines also meet in threes, fours and up to sevens, and the count depends on which of $4, 6, 12, 18, 24, 30, 42, 60, 84, 90, 120, 210$ divide $n$.

The figure shows $n=12$. Grey points lie on two lines, coloured points on three or more, and the centre lies on all six diameters.

## The question

The $n$ vertices give $\binom n2$ lines. A point of the plane is an *intersection point* if it lies on at least two of them. There are three kinds of intersection points:

- the $n$ vertices,
- the points inside the circumscribed circle, $I(n)$ of them,
- the points outside it, $X(n)$ of them.

The total is $V(n)=n+I(n)+X(n)$. Parallel lines do not meet, and points at infinity are not counted.

| $n$ | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 |
|---|---|---|---|---|---|---|---|---|---|---|
| $V(n)$ | 3 | 5 | 15 | 37 | 91 | 145 | 333 | 471 | 891 | 901 |
| $I(n)$ | 0 | 1 | 5 | 13 | 35 | 49 | 126 | 161 | 330 | 301 |
| $X(n)$ | 0 | 0 | 5 | 18 | 49 | 88 | 198 | 300 | 550 | 588 |

The $12$-gon has $66$ lines and the $11$-gon only $55$, yet the two have almost the same number of points. For even $n$ many lines are parallel and many points are shared by several lines, so the count drops.

## What was known

### Odd $n$

Rigby (1980) showed that for odd $n$ no three of the lines meet, except at the vertices. Each intersection point other than a vertex then comes from exactly one pair of lines. Counting the pairs of lines, and leaving out those that share a vertex or are parallel, gives

$$V(n)=\frac{n(n^3-7n^2+15n-1)}{8},\qquad I(n)=\binom n4,\qquad X(n)=\frac{n(n-1)(n-3)(2n-7)}{24}.$$

The numbers of bounded edges and bounded regions of the arrangement follow in the same way. Sidorenko (2021) gave these formulas in OEIS (A146212, A344899, A344857):

$$E(n)=\frac{n(n-1)(n^2-6n+11)}{4},\qquad F(n)=\frac{(n-1)^2(n^2-5n+8)}{8}.$$

<p align="center">
<img src="figures/arrangement-11.png" width="380" alt="The complete line arrangement of the regular 11-gon: every intersection point lies on exactly two lines">
</p>

### Points inside the circle

Poonen and Rubinstein (1998) counted the intersection points of the diagonals for every $n$, including the centre (OEIS A006561):

$$I(n)=\binom n4+\frac{-5n^3+45n^2-70n+24}{24}\delta_2-\frac{3n}{2}\delta_4+\frac{-45n^2+262n}{6}\delta_6+42n\delta_{12}+60n\delta_{18}+35n\delta_{24}-38n\delta_{30}-82n\delta_{42}-330n\delta_{60}-144n\delta_{84}-96n\delta_{90}-144n\delta_{120}-96n\delta_{210}.$$

Here $\delta_m=1$ if $m\mid n$ and $\delta_m=0$ otherwise. They also counted the regions into which the diagonals cut the polygon (A007678).

The key step of their proof is algebraic. Three diagonals meet in one point exactly when a certain sum of twelve roots of unity vanishes, and they classified all such sums. As a consequence, at most seven diagonals pass through a point other than the centre.

### Even $n$, the whole plane

Outside the circle, the count for even $n$ was open; Ryckelynck and Smoch (2025) note this.

## Results of this repository

**Paper I** gives the formulas for even $n$. For even $n\ge4$,

$$V(n)=\tfrac{1}{24}(3n^4-35n^3+186n^2-232n+24)-5n\delta_4-\tfrac{4n(15n-86)}{3}\delta_6+116n\delta_{12}+168n\delta_{18}+103n\delta_{24}-78n\delta_{30}-186n\delta_{42}-876n\delta_{60}-384n\delta_{84}-240n\delta_{90}-384n\delta_{120}-240n\delta_{210}.$$

Paper I also gives

- the number $X(n)$ of points outside the circle,
- the number $x_k(n)$ of those that lie on exactly $k$ lines,
- the numbers of bounded edges and bounded regions (OEIS A146212, A344899, A344857).

Outside the circle, at most seven lines pass through a point, and seven lines meet exactly when $30\mid n$. This is the same as what Poonen and Rubinstein found inside the circle.

<p align="center">
<img src="figures/arrangement-30.png" width="480" alt="The points of the 30-gon where three or more lines meet, coloured by the number of lines">
</p>

The figure shows $n=30$. Seven lines meet at $30$ points inside and at $30$ points outside the circle.

**Paper II** (in preparation) explains why the inside and the outside look alike. Relabel the vertices by $k\mapsto uk$, with $u$ coprime to $n$. This keeps every incidence of the arrangement (which lines pass through a common point), but it can move a point from inside the circle to outside. In the figure below, five lines meet at a point inside the $18$-gon (left). After the relabelling $k\mapsto 5k$ the same five lines meet outside the circle (right).

<p align="center">
<img src="figures/galois-18.png" width="640" alt="Five lines through a point inside the regular 18-gon, and the same five lines through a point outside the circle after relabelling the vertices by k to 5k">
</p>

| Paper | Main statement | Sources |
|---|---|---|
| I | For even $n$: the number of intersection points, the number of points outside the circle met by exactly $k$ lines, and the numbers of bounded edges and regions | [English](papers/01-even-polygons/en/even-polygons-en.tex), [日本語](papers/01-even-polygons/ja/even-polygons-ja.tex) |
| II | Galois conjugation of multiple points; points that stay inside the circle under every conjugation | in preparation |

## How the results are checked

[CLAIMS.md](CLAIMS.md) lists every claim with its status: proved by hand, computer-assisted, formalized in Lean, or checked numerically. The results of Paper I are checked in three independent ways.

**1. An exact computation (`proof/`).** The proof of Paper I has computational steps. The script `proof/run.py` carries them out in exact rational arithmetic, with the Python standard library only:

- it rebuilds Table 1 of Poonen and Rubinstein and the $118$ families of solutions;
- it builds the pieces for $3$ to $8$ lines and their Ehrhart quasi-polynomials;
- it compares the result with the formulas on every residue class modulo $2520$.

**2. An enumeration (`verify/`).** These scripts enumerate the intersection points exactly, without the classification used in the proof. They compare the counts with the formulas and with OEIS.

**3. A formalization in Lean 4 with Mathlib (`lean/`).** The following are formalized.

- **From geometry to algebra.** Whether several lines pass through one point is a polynomial condition at a root of unity. As a consequence, relabelling the vertices by $k\mapsto uk$ keeps every incidence (`PolygonLines.common_point_iff_relabel`).
- **The vanishing sums of roots of unity** used by Poonen and Rubinstein and by Paper I: Mann's theorem (`PolygonLines.mann`), Lemmas 2–4 and Table 1 of Poonen and Rubinstein (`PolygonLines.table107`, `PolygonLines.conj_decomp`), and the $118$ families of Paper I (`PolygonLines.cos_sum_eq_zero_iff`). The case that Poonen and Rubinstein checked with Mathematica is checked by the Lean kernel.
- **The counts outside the circle.** For every even $n\ge4$, $X(n)$ and $x_k(n)$ are given by the formulas of Paper I, and no $8$ lines meet outside the circle. The statement is `PolygonLines.ExteriorStatement`, with the formulas written as in the paper, and its proof is `PolygonLines.exteriorStatement`.
- **The main statement.** The formula for $V(n)$ (`PolygonLines.MainStatement`) is proved with the interior count $I(n)$ of Poonen and Rubinstein as a hypothesis (`PolygonLines.mainStatement_of_PR`).

Two parts are not formalized: the interior count $I(n)$ itself, and the numbers $E(n)$, $F(n)$ of edges and regions.

The proof of the counts outside the circle follows Paper I. The lines through a point outside the circle meet the circle in nested order, so sets of concurrent lines become lattice points in finitely many rational polytopes. On each residue class $n=2520t+\rho$, the number of these lattice points is a polynomial in $t$. The polytopes, the certificates of their properties and the counts are written as data in Lean files and checked by the Lean kernel (`decide +kernel`; `native_decide` is not used).

## Running the checks

```sh
python3 verify/run_all.py          # standard library only, under a minute
python3 verify/run_all.py --long   # also n = 420 and 840 (about 10 minutes)
python3 proof/run.py               # standard library only, about 12 minutes, 1.6 GB of memory
```

The Lean formalization has two targets. The default target contains the general theorems. The target `Full` adds the kernel checks of the data and the final theorems; it takes about 11 hours on one core, with each file under a memory limit of 6 GB.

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

`scripts/build-papers.sh` builds the PDFs with the TeX Live image used in [CI](.github/workflows/ci.yml).

## References

- B. Poonen and M. Rubinstein, The number of intersection points made by the diagonals of a regular polygon, *SIAM J. Discrete Math.* 11 (1998), 135–156.
- J. F. Rigby, Multiple intersections of diagonals of regular polygons, and related topics, *Geom. Dedicata* 9 (1980), 207–238.
- A. Sidorenko, Explicit formulas for odd-indexed terms in A344899, A146212, and A344857, attachment to OEIS, 2021.
- P. Ryckelynck and L. Smoch, Simuorb: a new method for generating and describing the intersection points of clique-arrangements, arXiv:2509.25234, 2025.
- The On-Line Encyclopedia of Integer Sequences, A006561, A007678, A146212, A344857, A344899.

## License

The Lean code and the scripts are licensed under the [Apache License 2.0](LICENSE).
The papers, the figures and the documents are licensed under [CC BY 4.0](LICENSE-CC-BY-4.0).
