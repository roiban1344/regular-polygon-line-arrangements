# Claims

Each row is one claim of a paper in this repository.

- **Theorem (formalized)**: proved in the paper, and the proof is checked by Lean 4 with Mathlib.
- **Theorem**: proved in the paper by hand.
- **Theorem (computer-assisted)**: proved in the paper, with steps that are exact computations (integers and rationals) done by the scripts named.
- **Numerical**: checked by computation in a stated range; not a proof.
- **Conjecture**: supported by the evidence named.

## Paper I: the intersection points for even n

| ID | Claim | Status | Evidence |
|---|---|---|---|
| I.1 | A point z lies on the line through points a ≠ b of the unit circle iff z + ab z̄ = a + b | Theorem (formalized) | Paper I Lemma 2.1; Lean `mem_lineThrough_iff` |
| I.2 | Two such lines meet iff ab ≠ cd (unless equal); three lines with ab ≠ cd are concurrent iff (a+b−e−f)(ab−cd) = (ab−ef)(a+b−c−d) | Theorem (formalized) | Paper I Prop. 2.2; Lean `exists_mem_inter_iff`, `concurrent_iff` |
| I.3 | Relabelling the vertices by k ↦ uk, gcd(u, n) = 1, preserves which sets of lines have a common point | Theorem (formalized) | Paper I Thm 3.1; Lean `common_point_iff_relabel` |
| I.4 | The lines through a point outside the circle meet it in nested order | Theorem | Paper I Lemma 5.1 |
| I.5 | The admissible arc lists form the pieces of §6; no 8 lines meet outside the circle | Theorem (computer-assisted) | Paper I §4, §6; `proof/run.py` |
| I.6 | Closed formulas for V(n), X(n), x_k(n), E(n), F(n) for even n | Theorem (computer-assisted) | Paper I Thm 1.1, §7; `proof/run.py` (all 1260 even residue classes mod 2520); checked independently by `verify/run_all.py` (exact enumeration without the classification: every even n ≤ 120 and n = 168, 180, 210; with `--long` also 420, 840; OEIS A146212, A344899, A344857) |
| I.7 | An enumeration of the exterior points from the 118 families agrees with the formulas for all even n ≤ 2520 | Numerical | Paper I §8 (not repeated here: it is implied by I.6, whose quasi-polynomials have period 2520) |
