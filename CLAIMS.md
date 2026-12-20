# Claims

Each row identifies a mathematical claim and its evidence. The preliminary results and conjectures of Paper II are linked to the research programme.

- **Theorem (formalized)**: proved in the paper, and the proof is checked by Lean 4 with Mathlib.
- **Theorem (formalized, given [PR])**: as above, except that one result of Poonen and Rubinstein, not formalized here, is a hypothesis of the Lean theorem.
- **Theorem**: proved in the paper by hand.
- **Theorem (computer-assisted)**: proved in the paper, with steps that are exact computations (integers and rationals) done by the scripts named.
- **Finite-range check**: verified in the stated range by computation.
- **Conjecture**: supported by the evidence named.

## Paper I: the intersection points for even n

| ID | Claim | Status | Evidence |
|---|---|---|---|
| I.1 | A point z lies on the line through points a ≠ b of the unit circle iff z + ab z̄ = a + b | Theorem (formalized) | Paper I Lemma 2.1; Lean `mem_lineThrough_iff` |
| I.2 | Two such lines meet iff ab ≠ cd (unless equal); three lines with ab ≠ cd are concurrent iff (a+b−e−f)(ab−cd) = (ab−ef)(a+b−c−d) | Theorem (formalized) | Paper I Prop. 2.2; Lean `exists_mem_inter_iff`, `concurrent_iff` |
| I.3 | Relabelling the vertices by k ↦ uk, gcd(u, n) = 1, preserves which sets of lines have a common point | Theorem (formalized) | Paper I Thm 2.7; Lean `common_point_iff_relabel` |
| I.4 | The lines through a point outside the circle meet it in nested order | Theorem (formalized) | Paper I Lemma 5.1; Lean `Oriented.exists_nested`, `Nested.unique` |
| I.5 | The arc lists of concurrent lines form the open polytopes of §6; no 8 lines meet outside the circle | Theorem (formalized) | Paper I §6 (Thms 6.2, 6.4), from the families of I.8; Lean `concurrent_iff_piece` (3 lines), `card_Lset4` … `card_Lset7` (unions of flats for 4 to 7 lines, data checked by the kernel in the target `Full`), `card_Lset_ge8`; also `proof/run.py` |
| I.6 | Closed formulas for V(n), X(n), x_k(n), E(n), F(n) for even n | Theorem (computer-assisted) | Paper I Thm 1.1, §§7–8; `proof/run.py` (all 1260 even residue classes mod 2520); checked independently by `verify/run_all.py` (enumeration with exact concurrency tests: every even n ≤ 120 and n = 168, 180, 210; with `--long` also 420, 840; OEIS A146212, A344899, A344857) |
| I.7 | An enumeration of the exterior points from the 118 families agrees with the formulas for all even n ≤ 2520 | Finite-range check | Finite-domain comparison implied by I.6, whose quasi-polynomials have period 2520; the listed result is included in the all-n computation |
| I.8 | For rational α_1, …, α_6, ∑ cos(π α_r) = 0 if and only if the six values cos(π α_r) are those of a member of one of 118 families (constants and parameter blocks) | Theorem (formalized) | Paper I §4; Lean `cos_sum_eq_zero_iff` (the families are `families`); the same list is computed independently by `proof/run.py` step 2 |
| I.9 | For even n ≥ 2, the closed formulas for X(n) and for x_k(n), 2 ≤ k ≤ 7 (part of I.6) | Theorem (formalized) | Paper I §7; Lean `exteriorStatement` (the formulas written as in the paper; from `card_extPoints_formula`, `card_xk_formula`; target `Full`; the quasi-polynomials are compared on all 1260 even residue classes mod 2520 by the kernel) |
| I.10 | For even n ≥ 4, the closed formula for V(n) (the main statement, part of I.6) | Theorem (formalized, given [PR]) | Lean `mainStatement_of_PR`: I.9 together with the count of the intersection points inside the circle by Poonen and Rubinstein, taken as a hypothesis |
| I.11 | For even n ≥ 4, the numbers L_k(n) of concurrent nested k-lists (k = 3, …, 7) are the quasi-polynomials of Paper I Thm 7.3; for odd n they vanish, and for k ≥ 8 they vanish for every n | Theorem (computer-assisted) | Paper I Thm 7.3; `proof/run.py` (compares on every residue class mod 2520) |
| I.12 | For odd n, no three lines meet at a point outside the circle (the part of Rigby's theorem on exterior points) | Theorem (computer-assisted) | Paper I Cor 7.4, from I.11; known from [Rigby] |
| I.13 | The bounded regions satisfy F(n) = R(n) + Σ_k (k−1) x_k(n), where R(n) is the number of regions inside the polygon; and E = F + V − 1 | Theorem | Paper I Prop 3.3, Cor 3.4 (Euler's formula) |
| I.14 | For even n ≥ 4, the numbers of exterior points on exactly 6 and 7 lines equal the numbers of interior points (other than the centre) on exactly 6 and 7 diagonals | Theorem (computer-assisted) | Paper I Cor 1.4: I.6 compared with the formulas of [PR] for a_6, a_7 |

## Results of Poonen and Rubinstein used in Paper I

| ID | Claim | Status | Evidence |
|---|---|---|---|
| PR.1 | Mann's theorem: in a minimal vanishing sum of roots of unity with rational coefficients, all z_i^m are equal for a squarefree m whose prime factors are at most the number of terms ([PR] Lemma 1) | Theorem (formalized) | Lean `mann` |
| PR.2 | For an odd prime p, the minimal relations among the 2p-th roots of unity are rotations of R_2 and R_p ([PR] Lemma 2) | Theorem (formalized) | Lean `minimal_two_p` |
| PR.3 | A minimal relation of weight < 2p among the Np-th roots (p ∤ N) not lying in one class μ_N ζ_p^b is (R_p : T_1, …, T_j) with minimal T_i ([PR] Lemma 3) | Theorem (formalized) | Lean `structure_of_minimal` |
| PR.4 | Every minimal relation of weight ≤ 12 is obtained by repeated use of (R_p : T_1, …, T_j) with p ∈ {2, 3, 5, 7, 11} (the structural part of [PR] Theorem 3) | Theorem (formalized) | Lean `table1`; the case p = 5, weight 10–12 is `no_minimal_thirty` |
| PR.5 | Every minimal relation of weight ≤ 12 is a rotation of one of 107 explicit relations ([PR] Theorem 3 and Table 1) | Theorem (formalized) | Lean `table107` (the list is `L107`) |
| PR.6 | The 107 relations fall into the types of [PR] Table 1, with the numbers given there | Theorem (computer-assisted) | `proof/run.py` step 1 (counts of the construction, compared with Table 1) |
| PR.7 | A relation of weight ≤ 12 stable under complex conjugation is a sum of minimal relations, each stable under conjugation or paired with its conjugate ([PR] Lemma 4) | Theorem (formalized) | Lean `conj_decomp`; the case that [PR] checks with Mathematica is the kernel computation `overlap6_ok` |

## Paper II: Galois conjugation and finite matrix groups

[English manuscript](papers/02-galois-orbits/en/galois-orbits-en.pdf) · [日本語論文](papers/02-galois-orbits/ja/galois-orbits-ja.pdf) · [Further research](docs/paper-ii.md)

| ID | Claim | Status | Evidence |
|---|---|---|---|
| II.1 | Relabelling by a unit preserves incidences and intersection multiplicities, acting on coordinates by the cyclotomic automorphism | Theorem | I.3 (formalized incidence statement); Paper II §2 |
| II.2 | In the illustrated seven-line configuration for $n=30$, the units $u\equiv\pm2\pmod 5$ send the exterior point inside; the other units preserve its exterior position | Theorem (computer-assisted) | [verify/galois_examples.py](verify/galois_examples.py) |
| II.3 | For $n\equiv30\pmod{60}$, any unit $u\equiv\pm2\pmod5$ induces a bijection between exterior and interior seven-fold points | Theorem (computer-assisted) | Paper II Theorem 1.4 and §5; II.10 is the complete orbit statement |
| II.4 | For a primitive four-vertex configuration of Galois orbit size $t$ modulo dihedral equivalence, $\varphi(d)\le48t$ | Theorem | Affine stabilizer acts faithfully on four vertices, see [the earlier finiteness bound](docs/paper-ii.md#the-earlier-small-orbit-finiteness-bound) |
| II.5 | Excluding the centre, the totally interior primitive four-vertex configurations with orbit size ≤2 comprise 11 kite classes and 30 non-kite classes (10 of size one and 20 of size two) | Theorem (computer-assisted) | [verify/galois_types.py](verify/galois_types.py), [data/galois-types.csv](data/galois-types.csv); II.6 gives the unrestricted non-kite classification |
| II.6 | Every non-kite, noncentral totally interior four-vertex configuration has denominator dividing 24 or 60. The 30 types are exhaustive, with projective groups A4 (3), S4 (5), A5 (22). The Galois orbit has size ≤2 | Theorem (computer-assisted) | Paper II Theorem 1.2, Lemma 3.1 and Appendix A; [verify/totally_interior.py](verify/totally_interior.py) and [data/monodromy-types.csv](data/monodromy-types.csv) |
| II.7 | Closed formulas for $T(n)$ and $T_k(n)$ for all $n\ge3$, including no noncentral totally interior points of multiplicity ≥6 | Theorem (computer-assisted) | Paper II Theorem 1.3, §4; finite reduction to gcd(n,240) and exact incidence enumeration in [verify/totally_interior.py](verify/totally_interior.py) |
| II.8 | The group generated by two companion matrices is finite iff the corresponding intersection is totally interior | Theorem | Paper II §2, invariant Hermitian form with off-diagonal entry $P$ (rank-two Beukers–Heckman criterion) |
| II.9 | All endpoints of lines through a normalized non-kite totally interior point belong to the 240th roots of unity | Theorem | Paper II Lemma 4.2 |
| II.10 | Complete high-multiplicity Galois orbit classification, including the absence of a global flipping unit for seven-fold points when 60 divides n | Theorem (computer-assisted) | Paper II Theorem 1.4, §5 and Appendix B; [verify/high_multiplicity.py](verify/high_multiplicity.py) |
| II.11 | For every even n ≥ 4 there are at least n floor((n−2)/4) totally exterior points | Theorem | Paper II §6, explicit family |

## Paper III — Moment simplices and finite reflection groups

[English manuscript](papers/03-moment-simplices/en/moment-simplices-en.pdf) · [日本語論文](papers/03-moment-simplices/ja/moment-simplices-ja.pdf) · [Further research](docs/paper-iii.md)

| ID | Claim | Status | Evidence |
|---|---|---|---|
| III.1 | Two distinct moment simplices have intersecting relative interiors exactly when their spectra are disjoint and alternate around the circle; the common point is unique | Theorem | Paper III §2, Vandermonde argument |
| III.2 | Total positive definiteness of the common Toeplitz form is equivalent to finiteness of the group generated by the companions | Theorem | Paper III §2 |
| III.3 | The support reduction by the greatest common divisor of the rank and nonzero moment indices preserves multiplicity and total positive definiteness | Theorem | Paper III §3.1 |
| III.4 | The number of spectra at a primitive totally positive definite nonzero point is at most 5 in rank 2, 3 in ranks 3 and 4, and 2 in rank ≥5 | Theorem | Paper III §3, primitive complex reflection group and finite rotation group classifications |
| III.5 | All bounds are sharp, with primitive triple points in ranks 3 and 4 whose normal reflection subgroups have types $G_{25}$ and $G_{32}$ | Theorem (explicit examples; exact arithmetic checked) | Paper III §4; [verify/moment_examples.py](verify/moment_examples.py) |
| III.6 | Universal chord multiplicity equals a spherical point-stabilizer order and the squared radius satisfies $|P|^2=(1+p\cdot q)/2$ | Theorem | Paper III §5 |
| III.7 | The 17 universal totally interior full chord configurations admitting a non-kite pair are obtained from binary polyhedral groups; they recover Paper II's counts | Theorem (computer-assisted) | Paper III §5.1; [verify/binary_polyhedra.py](verify/binary_polyhedra.py), [data/binary-polyhedral-chords.csv](data/binary-polyhedral-chords.csv) |
| III.8 | The primitive triple-point vectors in ranks 3 and 4 form finite sets up to root-of-unity rotations | Theorem | Paper III §6, normalizer and cyclic-vector argument |

The results of Paper III use mathematical proofs and exact computations. The Lean formalization currently concerns Paper I and the incidence statements described above.

## Paper IV — Fermat characters and totally exterior intersections

[English manuscript](papers/04-fermat-characters/en/fermat-characters-en.pdf) · [日本語論文](papers/04-fermat-characters/ja/fermat-characters-ja.pdf)

| ID | Claim | Status | Evidence |
|---|---|---|---|
| IV.1 | Normalized totally exterior chord pairs correspond to nondecomposable Hodge characters of the Fermat surface | Theorem | Paper IV §2, fractional-part identity |
| IV.2 | The Picard number is $1+3(n-1)(n-2)+\delta_2(n)+8B^-_2(n)/n$ | Theorem | Paper IV Theorem 1.2, character count |
| IV.3 | Three standard character families yield 32 affine chord-pair circles, and the exceptional configurations form 101 Galois orbits with primitive denominator at most 180 | Theorem (Aoki–Shioda classification with exact conversion and enumeration) | Paper IV §3; [verify/triangle_orbits.py](verify/triangle_orbits.py), [verify/fermat_exterior.py](verify/fermat_exterior.py), [data/fermat-exceptional-characters.csv](data/fermat-exceptional-characters.csv) |
| IV.4 | There are 173 universal full totally exterior chord sets of multiplicity at least three, with multiplicities 3, 4 and 5 in 167, 2 and 4 rotation classes | Theorem (computer-assisted) | Paper IV §4; exact norm and cyclotomic-factor calculation in [verify/fermat_exterior.py](verify/fermat_exterior.py), [data/totally-exterior-multiple-types.csv](data/totally-exterior-multiple-types.csv) |
| IV.5 | The formulas for $T^-_k(n)$ and $T^-(n)$ hold for all $n\ge3$ | Theorem (computer-assisted) | Paper IV Theorem 1.1 and §4; [data/totally-exterior-coefficients.csv](data/totally-exterior-coefficients.csv) |
| IV.6 | Interior conjugate fraction equals triangle ramification density; it concentrates at 1/3 for a uniform nonvertex intersection | Theorem | Paper IV §5, McMullen's equidistribution theorem and explicit angle transformation |
| IV.7 | An exact floor-sum variance formula for ordered distinct chord pairs | Theorem | Paper IV §5.1; verified by direct enumeration in [verify/triangle_orbits.py](verify/triangle_orbits.py) |

## Paper V — Direct interior coefficients

[English manuscript](papers/05-direct-interior-counts/en/direct-interior-counts-en.pdf) · [日本語論文](papers/05-direct-interior-counts/ja/direct-interior-counts-ja.pdf)

| ID | Claim | Status | Evidence |
|---|---|---|---|
| V.1 | The positive rational arc-list flats for 3–8 noncentral concurrent interior diagonals have the dimension distributions in Table 1; the eighth list is empty | Theorem (computer-assisted) | Paper V §2; [proof/interior_direct.py](proof/interior_direct.py), using PR Theorem 4 as the triple classification |
| V.2 | All relevant lattice counts are obtained from positive compositions, point indicators and the direct interval-count formula | Theorem | Paper V §3 |
| V.3 | Direct lattice counting yields every coefficient of the noncentral interior multiplicity distributions, interior total, and interior region count | Theorem (computer-assisted) | Paper V §4; [proof/interior_direct.py](proof/interior_direct.py), [data/pr-direct-coefficients.csv](data/pr-direct-coefficients.csv) |

The mathematical and exact-computation proofs in Papers IV and V have not yet been formalized in Lean. The existing formalized total-count theorem continues to take the Poonen–Rubinstein interior formula as a hypothesis.

## Paper VI: matching characters and higher-rank Hodge structures

[English manuscript](papers/06-hodge-matchings/en/hodge-matchings-en.pdf) · [日本語論文](papers/06-hodge-matchings/ja/hodge-matchings-ja.pdf)

| ID | Claim | Status | Evidence |
|---|---|---|---|
| VI.1 | Fermat-character ages of matching pairs recover the full hypergeometric Hodge profile via a polynomial identity; their extrema recover the width | Theorem | Paper VI §2, Fedorov's Hodge-number formula and the factorial rook polynomial identity; exact checks in `verify/hodge_matchings.py` |
| VI.2 | Two colour sets of equal size can remain separated in every conjugate only up to rank six, attained on a regular 42-gon | Theorem (computer-assisted) | Paper VI Theorem 3.2; complete Aoki–Shioda catalogue from Paper IV and `verify/separated_chords.py` (138 eligible lengths, exhaustive rank-seven search, independent witness) |
| VI.3 | Hodge width distribution via path graph traces and exact mean $4^r/\binom{2r}{r}-2$; convergence in probability of conjugate proportions | Theorem | Paper VI §4; `data/hodge-width-distribution.csv` |
| VI.4 | Rational Hodge class dimension via balanced ordered closed walks; formula for opposite-pair characters | Theorem | Paper VI §5, Shioda's character decomposition and multinomial counting |
| VI.5 | Ordered Hodge character counts for degrees 2–30 in ranks two and three | Finite-range check | `verify/hodge_matchings.py`, `data/fermat-hodge-walk-counts.csv`; rank two compared to Paper IV |

## Papers VII and VIII: Costas separation and surface generation

[Paper VII](papers/07-costas-separation/en/costas-separation-en.pdf) · [Paper VIII](papers/08-surface-generation/en/surface-generation-en.pdf)

| ID | Claim | Status | Evidence |
|---|---|---|---|
| VII.1 | Two rotation types of totally separated rank-six configurations, one Galois orbit, primitive denominator 42, count $n[42\mid n]$ | Theorem (computer-assisted) | Paper VII §1–2, `verify/costas_separation.py`, exact catalogue |
| VII.2 | Welch–Ruzsa difference sets for odd primes >=11 cannot fit in an open semicircle | Theorem | Paper VII §3, Dirichlet-kernel positivity |
| VII.3 | Complete rank-five classification, count formula and unique rank-six extension at denominator 42 | Theorem (computer-assisted) | Paper VII §4, `verify/rank_five_separation.py` |
| VIII.1 | Exact rational deficiencies for surface-character generation, fixed degree and arbitrary lifts | Theorem (computer-assisted) | Paper VIII Theorem 1.1, representation-theoretic reduction and `verify/surface_generation.py` |
| VIII.2 | Complete classification of full integral generation in both settings | Theorem (computer-assisted) | Paper VIII Theorem 1.2, finite arithmetic bounds, Smith normal forms and Aoki's exceptional generation |
| VIII.3 | Welch configurations and 2-, 3-distributions generate integrally in degrees 6, 20, 42 | Theorem (computer-assisted) | Paper VIII §5, exact Smith checks |
| VIII.4 | Exact length-seven obstructions at four displayed fixed degrees; retraction under prime extensions congruent to one | Theorem (computer-assisted for length certificates) | Paper VIII §6, `verify/hodge_length_obstructions.py`; prime-lift retraction proved by hand |

## Paper IX: The finite-to-infinite transition in separated configurations

[Paper IX](papers/09-lower-rank-separation/en/lower-rank-separation-en.pdf)

| ID | Claim | Status | Evidence |
|---|---|---|---|
| IX.1 | Rank three: one half-turn family and 3590 exceptional types (421 Galois orbits); rank four: 639 types (101 Galois orbits) | Theorem (computer-assisted) | Paper IX §1–3, affine congruences and `verify/lower_rank_separation.py` |
| IX.2 | Exact counts for ranks three and four | Theorem (computer-assisted) | Paper IX §1–2; half-turn family count proved by hand |
| IX.3 | Any three monochromatic vertices determine the rank-six configuration containing them; exact count of its rank-r deletions | Theorem (given VII.1) | Paper IX §4, Sidon property |
| IX.4 | Finite-field packing for every prime power q >=4; pair incidences, triple coverage 2/(q-2), block intersection numbers | Theorem | Paper IX §4, finite-field interpolation and double counting |
| IX.5 | Complete extensions to rank four and five; unique rank-six extension and denominator changes | Theorem (computer-assisted) | Paper IX §4, catalogue incidence computation |
| IX.6 | Complete unequal-size separation counts and sharp maximum larger sizes 34, 9, 6, 6, 6 | Theorem (computer-assisted) | Paper IX §5, `verify/asymmetric_separation.py`; balanced-catalogue extensions and exact subset counts |
| IX.7 | Arithmetic description of the 34-member class at chord length 1/6 and a 3+9 construction from roots of orders 2–5 | Theorem | Paper IX §5, least coprime residues and a Galois-invariant triple |
