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

## Paper II: Galois orbits (in preparation)

See the [research programme](docs/paper-ii.md) for the hypotheses, proof outline and open questions.

| ID | Claim | Status | Evidence |
|---|---|---|---|
| II.1 | Relabelling by a unit preserves incidences and intersection multiplicities, and acts on coordinates by the corresponding cyclotomic automorphism | Theorem | I.3 (formalized incidence statement); Paper II programme §1 (coordinate statement) |
| II.2 | In the illustrated seven-line configuration for $n=30$, the units $u\equiv\pm2\pmod 5$ send the exterior point inside; the other units preserve its exterior position | Theorem (computer-assisted) | [verify/galois_examples.py](verify/galois_examples.py), exact incidence and chord-crossing checks for all eight units modulo 30 |
| II.3 | For $n\equiv30\pmod{60}$, any unit $u\equiv\pm2\pmod5$ induces a bijection between exterior and interior seven-fold points | Theorem (computer-assisted) | II.2, I.14 and the noncentral interior multiplicity bound; embedding and rotation argument in the programme §2 |
| II.4 | For a primitive four-vertex configuration of Galois orbit size $t$ modulo dihedral equivalence, $\varphi(d)\le48t$ | Theorem | Programme §3, faithful action of the affine stabilizer on four vertices |
| II.5 | Excluding the centre, the totally interior primitive four-vertex configurations whose orbits have size at most two comprise 11 kite classes and 30 non-kite classes. Of the latter, 10 have orbit size one and 20 have size two, with the latter fixed exactly by units $\equiv\pm1\pmod5$ | Theorem (computer-assisted) | II.4 and exhaustive integer enumeration in [verify/galois_types.py](verify/galois_types.py); [data/galois-types.csv](data/galois-types.csv) |
| II.6 | Every non-kite totally interior four-vertex configuration has orbit size at most two | Conjecture | Programme §4, Conjecture A |
| II.7 | Proposed formulas for noncentral totally interior point counts $T(n)$ and $T_k(n)$ | Conjecture | Programme §4 |
