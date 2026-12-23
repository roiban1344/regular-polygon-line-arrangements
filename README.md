# Lines through the vertices of a regular polygon

[日本語](README.ja.md) · [Paper I (PDF)](papers/01-even-polygons/en/even-polygons-en.pdf) · [Data](data/counts.csv) · [Paper II (PDF)](papers/02-galois-orbits/en/galois-orbits-en.pdf) · [Paper III (PDF)](papers/03-moment-simplices/en/moment-simplices-en.pdf) · [Paper IV (PDF)](papers/04-fermat-characters/en/fermat-characters-en.pdf) · [Paper VI (PDF)](papers/06-hodge-matchings/en/hodge-matchings-en.pdf) · [Paper VII (PDF)](papers/07-costas-separation/en/costas-separation-en.pdf) · [Paper VIII (PDF)](papers/08-surface-generation/en/surface-generation-en.pdf) · [Paper X (PDF)](papers/10-root-polytope-intersections/en/root-polytope-intersections-en.pdf) · [Paper XI (PDF)](papers/11-cyclotomic-intersections/en/cyclotomic-intersections-en.pdf)

Join every pair of vertices of a regular $n$-gon by an entire line. How many distinct intersection points do these lines form in the plane?

There are **68,643** intersection points for the regular 29-gon, but only **51,661** for the regular 30-gon. Why can adding vertices decrease the number of intersections? In the even case, many lines are parallel and several lines can meet at the same point. The number of coincidences depends on the divisors of $n$.

<p align="center">
  <img src="figures/arithmetic-counts.png" width="850" alt="Total intersection counts for n from 20 to 40, and counts per vertex of exterior points of multiplicity six and seven">
</p>

Paper I determines closed formulas for the whole arrangement, completing the even case left open in the work of [Ryckelynck and Smoch (2025)](https://arxiv.org/abs/2509.25234). The exterior formulas are formalized in Lean 4. At most seven lines meet at an exterior point, and the bound is attained precisely for multiples of 30.

<p align="center">
  <img src="figures/seven-lines.png" width="480" alt="Seven lines of the regular 30-gon meeting outside the unit circle, with numbered endpoints">
</p>

*Seven lines meet at an exterior point of the regular 30-gon. Their endpoint pairs are given in the figure and in Paper I.*

## Read the research

| Paper | Subject | Material |
|---|---|---|
| I | Intersection formulas and direct interior coefficients | [English PDF](papers/01-even-polygons/en/even-polygons-en.pdf) · [日本語 PDF](papers/01-even-polygons/ja/even-polygons-ja.pdf) · [English TeX](papers/01-even-polygons/en/even-polygons-en.tex) · [日本語 TeX](papers/01-even-polygons/ja/even-polygons-ja.tex) · [Coefficients](data/pr-direct-coefficients.csv) |
| II | Galois orbits and totally interior points | [English PDF](papers/02-galois-orbits/en/galois-orbits-en.pdf) · [日本語 PDF](papers/02-galois-orbits/ja/galois-orbits-ja.pdf) · [Further research](docs/paper-ii.md) |
| III | Moment simplices and finite reflection groups | [English PDF](papers/03-moment-simplices/en/moment-simplices-en.pdf) · [日本語 PDF](papers/03-moment-simplices/ja/moment-simplices-ja.pdf) · [Further research](docs/paper-iii.md) |
| IV | Galois signatures and Fermat surfaces | [English PDF](papers/04-fermat-characters/en/fermat-characters-en.pdf) · [日本語 PDF](papers/04-fermat-characters/ja/fermat-characters-ja.pdf) · [Exceptional characters](data/fermat-exceptional-characters.csv) |
| VI | Fermat characters and higher-rank hypergeometric Hodge numbers | [English PDF](papers/06-hodge-matchings/en/hodge-matchings-en.pdf) · [日本語 PDF](papers/06-hodge-matchings/ja/hodge-matchings-ja.pdf) · [Width data](data/hodge-width-distribution.csv) |
| VII | Complete separation classification and Welch–Ruzsa Sidon sets | [English PDF](papers/07-costas-separation/en/costas-separation-en.pdf) · [日本語 PDF](papers/07-costas-separation/ja/costas-separation-ja.pdf) · [Rank-six catalogue](data/separated-rank-six-types.csv) · [Rank-five catalogue](data/separated-rank-five-types.csv) · [Rank-three catalogue](data/separated-rank-three-exceptional-types.csv) · [Rank-four catalogue](data/separated-rank-four-types.csv) · [Unequal-size counts](data/asymmetric-separation-coefficients.csv) |
| VIII | Complete degree classification for generating Hodge characters from Fermat surfaces | [English PDF](papers/08-surface-generation/en/surface-generation-en.pdf) · [日本語 PDF](papers/08-surface-generation/ja/surface-generation-ja.pdf) · [Rank data](data/surface-generation-ranks.csv) |
| X | Vertex-line intersections of root and regular polytopes | [English PDF](papers/10-root-polytope-intersections/en/root-polytope-intersections-en.pdf) · [日本語 PDF](papers/10-root-polytope-intersections/ja/root-polytope-intersections-ja.pdf) · [Extremal sections](papers/10-root-polytope-intersections/certificates/120-cell-extremal-sections.csv) |
| XI | Intersections over real abelian fields and lifts of polygon vertex lines | [English PDF](papers/11-cyclotomic-intersections/en/cyclotomic-intersections-en.pdf) · [日本語 PDF](papers/11-cyclotomic-intersections/ja/cyclotomic-intersections-ja.pdf) · [Coefficient-field counts](data/cyclotomic-parameter-counts.csv) |
| XII | Rational squared radii and cyclotomic Weil numbers | [English PDF](papers/12-cyclotomic-weil-numbers/en/cyclotomic-weil-numbers-en.pdf) · [日本語 PDF](papers/12-cyclotomic-weil-numbers/ja/cyclotomic-weil-numbers-ja.pdf) · [Reproduction](papers/12-cyclotomic-weil-numbers/README.md) |
| XIII | Geometric Picard numbers of Fermat surfaces | [English PDF](papers/13-fermat-picard/en/fermat-picard-en.pdf) · [日本語 PDF](papers/13-fermat-picard/ja/fermat-picard-ja.pdf) · [Reproduction](papers/13-fermat-picard/README.md) |
| XV | Elementary derivation of the interior and exterior intersection formulas | [English PDF](papers/15-elementary-polygon-intersections/en/elementary-intersections-en.pdf) · [日本語 PDF](papers/15-elementary-polygon-intersections/ja/elementary-intersections-ja.pdf) · [Reproduction](papers/15-elementary-polygon-intersections/README.md) |

Paper V has been incorporated into Paper I, and Paper IX into Paper VII. The remaining paper numbers and historical claim IDs are retained for stable references.

- [Manuscript writing conventions (日本語)](papers/WRITING-GUIDE.md) govern notation, graphs and tables, and proof documentation.
- [Illustrated reading guide (日本語)](docs/reading-guide.ja.md) explains the progression from chords to Hodge structures.
- For the main theorems, see §1 of Paper I and [the count table](data/README.md).
- For the geometric idea, see the worked example below and §§5–7 of Paper I.
- For the computational and formal proofs, see [the reproduction guide](docs/reproduction.md) and [the claim index](CLAIMS.md).
- [Released versions](../../releases) record the published snapshots.

## The arrangement and its counts

The $n$ vertices determine $\binom n2$ lines. The intersection points on the unit circle are precisely the vertices. Let $I(n)$ and $X(n)$ count intersection points inside and outside the circle, respectively, and let $x_k(n)$ count exterior points incident with exactly $k$ lines. Then

```math
V(n)=n+I(n)+X(n),\qquad X(n)=\sum_{k=2}^{7}x_k(n).
```


Here are selected values. $E(n)$ counts bounded edges and $F(n)$ counts bounded regions. The [complete CSV table](data/counts.csv) covers $3\le n\le2520$.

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

## Main results of Paper I

The interior count was obtained by Poonen and Rubinstein (1998). Rigby's theorem implies that for odd $n$, every nonvertex intersection point has multiplicity two. Sidorenko (2021) gave the formulas for the whole arrangement in that case. The new result is the exterior count and multiplicity distribution for even $n$, from which the total count and the counts of bounded edges and regions follow.

Write $\delta_m(n)=1$ when $m\mid n$ and $0$ otherwise. Combining the even and odd cases, for every $n\ge3$ the total is

```math
\begin{aligned}
V(n)={}&\frac{n(n^3-7n^2+15n-1)}{8}-\frac{14n^3-141n^2+229n-24}{24}\,\delta_2\\
&-5n\,\delta_4-\frac{4n(15n-86)}{3}\,\delta_6+116n\,\delta_{12}+168n\,\delta_{18}+103n\,\delta_{24}\\
&-78n\,\delta_{30}-186n\,\delta_{42}-876n\,\delta_{60}-384n\,\delta_{84}\\
&-240n\,\delta_{90}-384n\,\delta_{120}-240n\,\delta_{210}.
\end{aligned}
```

The exterior count for every $n\ge3$ is

```math
\begin{aligned}
X(n)={}&\frac{n(n-1)(n-3)(2n-7)}{24}-\frac{n(3n^2-32n+53)}{8}\,\delta_2\\
&-\frac{7n}{2}\,\delta_4+n\Bigl(71-\frac{25n}{2}\Bigr)\delta_6+74n\,\delta_{12}+108n\,\delta_{18}+68n\,\delta_{24}\\
&-40n\,\delta_{30}-104n\,\delta_{42}-546n\,\delta_{60}-240n\,\delta_{84}\\
&-144n\,\delta_{90}-240n\,\delta_{120}-144n\,\delta_{210}.
\end{aligned}
```

These are quasi-polynomials with common period $2520$. Each residue class of $n$ gives a polynomial. The terms with large divisors arise from isolated geometric configurations, while positive-dimensional families of concurrent lines contribute higher-degree terms.

### Multiplicity inside and outside the circle

For even $n\ge8$, the maximal exterior multiplicity agrees with the maximal interior multiplicity away from the centre.

| Condition | Maximum |
|---|---:|
| $6\nmid n$ | 3 |
| $6\mid n$, $30\nmid n$, $n\ne12$ | 5 |
| $n=12$ | 4 |
| $30\mid n$ | 7 |

For $n=4$ there are no exterior points, and for $n=6$ the maximum exterior multiplicity is 2. In particular,

```math
x_6(n)=4n(\delta_{30}-\delta_{60}),\qquad x_7(n)=n(\delta_{30}+4\delta_{60}).
```

Both formulas agree with Poonen and Rubinstein's interior counts after the centre is excluded. At $n=30$ the distribution illustrates the comparison.

| $k$ | 2 | 3 | 4 | 5 | 6 | 7 |
|---|---:|---:|---:|---:|---:|---:|
| Interior (excluding centre) | 13,800 | 2,250 | 420 | 180 | 120 | 30 |
| Exterior | 29,310 | 4,350 | 780 | 240 | 120 | 30 |

<p align="center">
  <img src="figures/arrangement-30.png" width="460" alt="Interior and exterior multiple points of the regular 30-gon coloured by multiplicity">
</p>

## Why lattice points appear

Lines concurrent outside the circle meet it in nested order $a_1,a_2,\ldots,a_k,b_k,\ldots,b_2,b_1$. Their configuration is recorded by the integer arc lengths $g_1,\ldots,g_{2k}$ between consecutive endpoints. Dividing them by $n$ gives rational coordinates $G$.

<p align="center">
  <img src="figures/geometry-to-lattice.png" width="850" alt="Three concurrent lines of the 12-gon alongside the lattice points of a two-dimensional polytope; parallel lists are crossed out">
</p>

For the three lines on the left, the arc list is $(1,1,3,2,2,3)$. Its normalized coordinates lie in the two-dimensional polytope

```math
G=(u,u,v,w,w),\qquad u,v,w>0,\qquad u+v+w=\tfrac12.
```

For even $n$, the number of lattice points in this open polytope dilated by $n$ is $\binom{n/2-1}{2}$. The condition $u=w$ must be excluded because the first two lines are parallel. At $n=12$ there are ten lattice points, two of which lie on this diagonal. The remaining eight are concurrent arc lists from this one polytope.

The proof generalizes this example. Concurrency of three lines reduces to a rational trigonometric equation whose solutions consist of 118 families. Linear constraints from these families give 2,614 polytopes before removing parallel cases. The construction for more lines yields ten isolated configurations for seven lines and no admissible configurations for eight. Ehrhart theory counts lattice points in the polytopes, Möbius inversion handles overlaps, and binomial inversion recovers the intersection counts.

### Paper I — Deriving every coefficient of the interior formula

Poonen and Rubinstein determined the coefficients of the interior formula from finitely many polygon counts after establishing restrictions on its form. Using their classification of three concurrent diagonals, Paper I constructs the larger configurations by exact affine intersections. Positive compositions and floor and ceiling functions count the lattice points directly. Möbius and binomial inversion then give the coefficients without polynomial interpolation.

<p align="center"><img src="figures/pr-coefficient-contributions.png" width="730" alt="Signed incidence contributions to the interior count coefficients for divisors 30 and 60"></p>

For example, let $b_j$ count sets of $j$ diagonals meeting at a noncentral interior point. The coefficient of $n\delta_{30}$ in $I(n)$ is obtained by summing the signed contributions of $b_3,\ldots,b_7$,

```math
-2\cdot96+3\cdot95-4\cdot45+5\cdot11-6\cdot1=-38.
```

All the coefficients of the interior count, region count and multiplicity distributions agree with the original formulas. See [Paper I](papers/01-even-polygons/en/even-polygons-en.pdf) and the [coefficient table](data/pr-direct-coefficients.csv).

## Paper II — Galois orbits

Relabelling the vertices by $k\mapsto uk$ with $\gcd(u,n)=1$ preserves incidences and multiplicities. This Galois action can move a point across the circle, as illustrated for $n=18$, $u=5$.

<p align="center">
  <img src="figures/galois-18.png" width="720" alt="Five concurrent lines inside an 18-gon and their exterior conjugate under multiplication by five">
</p>

Paper II resolves the classification and the intersection counts for points whose conjugates all stay inside the circle. The connection is with finite matrix groups. For a nonvertex intersection $P$, two companion matrices associated with the incident lines preserve the Hermitian form

```math
H(P)=\begin{pmatrix}1&P\\\overline P&1\end{pmatrix}.
```

Every conjugate of $P$ is inside exactly when the corresponding group is finite. Finite projective groups therefore reduce the geometry to kites and 30 exceptional four-vertex configurations.

| Projective group | Non-kite configurations |
|---|---:|
| Tetrahedral $A_4$ | 3 |
| Octahedral $S_4$ | 5 |
| Icosahedral $A_5$ | 22 |

<p align="center"><img src="figures/totally-interior-types.png" width="730" alt="Thirty non-kite configurations with all conjugates inside the circle"></p>

The resulting count $T(n)$ of noncentral totally interior points for even $n$ is

```math
\begin{aligned}
T(n)={}&\frac{n(n-2)}4-\frac n2\delta_4\\
&+n(\delta_6+2\delta_{10}+2\delta_{12}+2\delta_{20}+\delta_{24}+4\delta_{30}+4\delta_{60}).
\end{aligned}
```

For odd $n$, $T(n)=6n\delta_{15}$. The multiplicity formulas and the full six- and seven-fold Galois orbit classification are in [Paper II](papers/02-galois-orbits/en/galois-orbits-en.pdf). The [further research programme](docs/paper-ii.md) discusses totally exterior points, the proportion of interior conjugates and the extension developed in Paper III.

## Paper III — From Platonic solids to reflection groups

For a noncentral intersection whose conjugates all stay inside the circle, consider the projective rays corresponding to the two vectors defining a companion matrix. They lie on the sphere and belong to one orbit of a finite rotation group. The number of concurrent roots-of-unity chords is the stabilizer order of one of these rays. For the rays represented by sphere points $p,q$, the squared radius of the intersection is

```math
|P|^2=\frac{1+p\cdot q}{2}.
```

<p align="center"><img src="figures/icosahedron-chords.png" width="800" alt="An orbit pair on an icosahedron and its five corresponding concurrent chords in a regular 60-gon"></p>

The two five-fold types arise from the dot products $\pm1/\sqrt5$ of icosahedral vertices. The quaternion coordinates of the three binary polyhedral groups give all 17 full chord sets admitting a non-kite pair, with exact radii in the [catalogue](data/binary-polyhedral-chords.csv). The binary icosahedral group is geometrically realized by the vertices of the regular 600-cell.

In higher rank, replace the chord by a simplex spanned by $r$ points of the trigonometric moment curve

```math
M_r(\lambda)=(\lambda,\lambda^2,\ldots,\lambda^{r-1}),\qquad \lambda\in\mu_\infty.
```

A common relative interior point $z=(z_1,\ldots,z_{r-1})$ determines a Toeplitz Hermitian form $H(z)=(z_{j-i})$, where $z_0=1$ and $z_{-j}=\overline{z_j}$. When every conjugate form is positive definite, the associated companion matrices generate a finite unitary group. After reducing the moment support by $b=\gcd(r,\{j:z_j\ne0\})$, the reduced rank is $d=r/b$. The following sharp bounds hold for nonzero points, universally over all roots of unity.

| Reduced rank | Maximum number of simplices |
|---|---:|
| 2 | 5 |
| 3 or 4 | 3 |
| 5 and above | 2 |

The upper bounds follow from the classification of finite primitive complex reflection groups. The exceptional groups $G_{25}$ and $G_{32}$ occur in the rank-three and rank-four sharp examples.

<p align="center"><img src="figures/moment-spectra.png" width="760" alt="Three pairwise interlacing spectra in each of ranks three and four"></p>

Each colour labels a simplex. The three simplices have a unique common relative interior point under every Galois conjugation. [Paper III](papers/03-moment-simplices/en/moment-simplices-en.pdf) proves the bound and finiteness of the primitive triple-intersection catalogues in ranks three and four. The [research programme](docs/paper-iii.md) describes how to compute those catalogues.

## Paper IV — Chord intersections and Fermat surfaces

Normalize a pair of chords to have endpoint angles $(0,x),(y,z)$ in turns. The four successive differences

```math
(b_0,b_1,b_2,b_3)=(y,x-y,z-x,-z)
```

give a character of the Fermat surface $X_n: Z_0^n+Z_1^n+Z_2^n+Z_3^n=0$. The fractional parts of its four entries add up to 2 at every conjugation exactly when the valid chord pair meets outside the circle in every conjugation. The Aoki–Shioda classification of Hodge characters then gives 32 affine families and 101 exceptional Galois orbits, all exceptional primitive denominators at most 180.

<p align="center"><img src="figures/totally-exterior-families.png" width="840" alt="Four families of chord pairs whose extended lines intersect outside the circle under every conjugation"></p>

There is an exact relation between the Picard number of the surface and the number $B^-_2(n)$ of unordered pairs of lines meeting at a totally exterior point.

```math
\rho(X_n)=1+3(n-1)(n-2)+\delta_2(n)+\frac{8}{n} B^-_2(n).
```

The full exterior classification gives 173 universal configurations of multiplicity at least three (167 of multiplicity 3, two of multiplicity 4 and four of multiplicity 5). It yields the exact point counts, including the leading term

```math
T^-(n)=(3\delta_2(n)+\delta_3(n))n^2+O(n).
```

The [complete coefficients](data/totally-exterior-coefficients.csv) and [full multiple-point catalogue](data/totally-exterior-multiple-types.csv) are available. Paper IV also identifies the fraction of interior conjugates with the ramification density in the moduli space of triangles studied by McMullen (2025), proving concentration at $1/3$ for a uniformly chosen intersection. The complete derivation is in [Paper IV](papers/04-fermat-characters/en/fermat-characters-en.pdf).

## Paper VI — Hodge numbers from circular matchings

For two colour sets of $r$ vertices, choose a perfect matching in each direction. The oriented differences define a character of the Fermat hypersurface of dimension $2r-2$. The Hodge types of these matching characters determine a polynomial whose roots recover the complete Hodge profile of the hypergeometric local system. The Hodge width has the following sharp extremal property: two colour sets that occupy separate arcs in every Galois conjugate have equal cardinality at most six. The bound is attained on a regular 42-gon.

<p align="center"><img src="figures/separated-rank-six.png" width="730" alt="Three conjugates of a rank-six separated configuration on a regular 42-gon"></p>

[Paper VI](papers/06-hodge-matchings/en/hodge-matchings-en.pdf) gives the proof and exact Hodge width distributions. The [illustrated guide (日本語)](docs/reading-guide.ja.md) introduces the successive connections from chord geometry to these Hodge structures.

## Paper VII — Complete separation classification and the finite-field structure of 42

There are exactly two totally separated rank-six rotation types up to colour exchange, forming one Galois orbit. The extremal configuration is the graph of a primitive root of $\mathbb F_7$ in Chinese remainder coordinates, namely the Welch–Ruzsa cyclic Sidon construction. A Fourier positivity argument excludes even a single semicircular placement of a Welch–Ruzsa set for odd primes $p\ge11$.

<p align="center"><img src="figures/costas-rank-six.png" width="735" alt="The Welch graph over the finite field of order seven and its corresponding 42-gon configuration"></p>

The rank-five configurations are also completely classified: 57 rotation/colour-exchange types and ten Galois orbits, supported at denominators 20, 24, 30, 42 and 60. Their count is $n([20\mid n]+[24\mid n]+4[30\mid n]+36[42\mid n]+2[60\mid n])$. Exactly the denominator-42 types extend to rank six, each uniquely.

### When the finite catalogues become infinite

At rank four there are 639 rotation/colour-exchange types, forming 101 Galois orbits. At rank three, the single one-parameter family
$A_t=\{0,t,1/2-t\}$, $B_t=A_t+1/2$ coexists with 3590 exceptional types (421 Galois orbits). The resulting count grows quadratically along even degrees, whereas the rank-four through rank-six counts are linear in the degree.

<p align="center"><img src="figures/rank-three-family.png" width="735" alt="Three configurations from the half-turn family on polygons of increasing size"></p>

The Sidon property implies that any three points of one colour of a rank-six configuration determine the entire two-colour configuration uniquely. Exactly $n\binom{6}{r}^2[42\mid n]$ rank-$r$ configurations extend to rank six for $r=3,4,5$. This packing generalizes to every finite field of order $q\ge4$, and covers exactly $2/(q-2)$ of the triples with distinct rows and columns. Some lower-rank extensions require increasing the primitive denominator: for instance a rank-four configuration on the 10-gon has two rank-five extensions on the 20-gon.

<p align="center"><img src="figures/rank-four-degree-lift.png" width="735" alt="A rank-four configuration on a regular 10-gon and two rank-five extensions on the 20-gon"></p>

When the colours have different sizes, the maximum larger size for smaller sizes 2, 3, 4, 5, 6 is respectively **34, 9, 6, 6, 6**. The extremal pairs of sizes 2+34 and 3+9 have primitive denominators 360 and 60, and their exact counts are $n[360\mid n]$ and $9n[60\mid n]$. All unequal-size counts are also determined. For 3+9, one construction takes $A=\{-1/6,0,1/6\}$ and $B$ to consist of all primitive roots of orders 2 through 5, in angle coordinates.

<p align="center"><img src="figures/asymmetric-extremal.png" width="735" alt="Extremal unequal configurations on polygons of sizes 360, 60 and 42"></p>

## Paper VIII — Which Fermat degrees admit surface generation?

The complete catalogue of surface Hodge characters gives exact rank formulas for the subgroup generated by surfaces in every Fermat degree, either at fixed degree or allowing lifts. Apart from degrees $2^a3^b$, primes and twice primes, full integral generation at fixed degree occurs precisely at 15, 20, 21, 28, 30, 42, 60, 66, 78 and 84. Allowing degree lifts adds 33 and 39. The extremal Welch configurations and 2- and 3-distribution relations generate the full Hodge-character modules in degrees 6, 20 and 42. These are generation results for the specified algebraic constructions; the general algebraicity question also involves higher-dimensional cycles.

<p align="center"><img src="figures/surface-generation-deficiency.png" width="735" alt="Rank deficiencies of surface generation by degree, showing the improvement after lifts"></p>

## Reproduce the results

```sh
python3 verify/run_all.py        # independent enumeration-based check
python3 scripts/count_table.py   # regenerate the CSV using the closed formulas
python3 proof/run.py             # exact rational computation of the proof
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

The exterior formulas are proved in Lean as `PolygonLines.exteriorStatement` (target `Full`). The total count theorem `PolygonLines.mainStatement_of_PR` uses the interior formula of Poonen and Rubinstein as a hypothesis. Paper IV and the interior derivation in Paper I use exact Python computations, using python-flint for the cyclotomic-field calculations in Paper IV. See [CLAIMS.md](CLAIMS.md) for the status of each result and the [reproduction guide](docs/reproduction.md) for build commands and proof dependencies.

| Path | Contents |
|---|---|
| [papers/](papers/) | Bilingual papers and TeX sources |
| [data/](data/) | Formula-generated count table and OEIS reference files |
| [figures/](figures/) | Illustrations and graphs |
| [scripts/](scripts/) | Regeneration of the figures, data and PDFs |
| [proof/](proof/) | Exact rational polytope and quasi-polynomial computation |
| [verify/](verify/) | Enumeration-based checks and closed formulas |
| [lean/](lean/) | Lean 4 / Mathlib proofs and certificates |
| [docs/](docs/) | Research programme and reproduction guide |

## References

1. B. Poonen and M. Rubinstein, The number of intersection points made by the diagonals of a regular polygon, *SIAM J. Discrete Math.* 11 (1998), 135–156. [doi:10.1137/S0895480195281246](https://doi.org/10.1137/S0895480195281246), [arXiv:math/9508209](https://arxiv.org/abs/math/9508209) (the arXiv version corrects a typo in the published formulas).
2. J. F. Rigby, Multiple intersections of diagonals of regular polygons, and related topics, *Geom. Dedicata* 9 (1980), 207–238. [doi:10.1007/BF00147438](https://doi.org/10.1007/BF00147438)
3. A. Sidorenko, [Explicit formulas for odd-indexed terms in A344899, A146212, and A344857](https://oeis.org/A344857/a344857.txt), attachment to OEIS, 2021.
4. P. Ryckelynck and L. Smoch, Simuorb: a new method for generating and describing the intersection points of clique-arrangements, 2025. [arXiv:2509.25234](https://arxiv.org/abs/2509.25234)
5. The On-Line Encyclopedia of Integer Sequences: [A006561](https://oeis.org/A006561) (interior points), [A007678](https://oeis.org/A007678) (regions inside the polygon), [A146212](https://oeis.org/A146212) (all intersection points), [A344899](https://oeis.org/A344899) (bounded edges), [A344857](https://oeis.org/A344857) (bounded regions).


## Papers X and XI — from the regular polygon to regular polytopes

The same normalized radii $\phi^{-1},\phi$ occur at sevenfold points of the regular 30-gon, threefold points of a Coxeter orbit of the 600-cell, 13-fold points of the full 600-cell and 33-fold points of the 120-cell. Paper X assembles the multiplicity from central polygon sections. In the 600-cell, six decagonal sections each give two further lines through the same diameter, so $m=1+6(3-1)=13$. Paper XI proves the criterion under which a Coxeter-plane projection preserves the intersections whose affine coefficients belong to a specified real field.

Across all convex regular polytopes of dimension at least three, the normalized squared radii comprise $\mathbb Q\cap[0,1)$ and 428 further values, with maximum $88+39\sqrt5$. The sharp noncentral interior and exterior multiplicities are 35 and 33, including dimension two; the exterior diagonal-only maximum is 29. All three are attained by the 120-cell. The entire normalized-root spectrum for irreducible finite real reflection groups of rank at least three has 53 values.

These are preprints with mathematical proofs and exact finite computations. The new Lean library checks the foundational incidence, finite-field separation and counting lemmas. The full theorems and exceptional catalogues have the proof status specified in [CLAIMS](CLAIMS.md). Independent human peer review is pending.

[Ordinary 30-gon and the three retained lines (figure)](papers/11-cyclotomic-intersections/figures/sevenfold-lift.pdf) · [Reproduction](docs/reproduction.md)

## License

The Lean code and the scripts are licensed under the [Apache License 2.0](LICENSE).
The papers, the figures and the documents are licensed under [CC BY 4.0](LICENSE-CC-BY-4.0).
