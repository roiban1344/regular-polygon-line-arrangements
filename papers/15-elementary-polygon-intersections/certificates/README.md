# Exact catalogues and coefficient certificates (Paper XV)

The CSV files were regenerated from the rotation-chain construction in §6
on 2026-12-22. All fractions are exact reduced rationals. The order of rows
does not encode a geometric equivalence beyond the stated normalizations.

| File | Contents |
|---|---|
| [minimal-chains.csv](minimal-chains.csv) | 107 minimal closed direction multisets, normalized up to rotation. Exponents use modulus 2310; `period` is the least common multiple of their orders. |
| [angular-families.csv](angular-families.csv) | 118 reflection-stable families of six angles, in half-turn units. A space-separated block `c1 c2 ...` represents the entries `Y+c1, Y+c2, ...` with its own free variable Y. A semicolon separates blocks; fixed angles have no variable. |
| [raw-triples.csv](raw-triples.csv) | 7,642 initial three-chord pieces, including central or parallel pieces. |
| [arc-catalogue.csv](arc-catalogue.csv) | 13,161 retained affine pieces from three through eight chords, in the interior and exterior orders of §7. |
| [catalogue-counts.csv](catalogue-counts.csv) | Number of retained pieces by side, chord count and affine dimension, including zero counts. |
| [interior-contributions.csv](interior-contributions.csv) | 9,448 signed contributions to interior subset counts (before multiplying by n/(2j)). |
| [exterior-contributions.csv](exterior-contributions.csv) | 3,689 signed contributions beyond the nine geometric exterior planes (before multiplying by n/2). |
| [interior-coefficients.csv](interior-coefficients.csv) | Divisor-indicator coefficients for all interior moments, multiplicities, intersection and region counts. |
| [exterior-coefficients.csv](exterior-coefficients.csv) | Divisor-indicator coefficients for exterior moments and X/n for even n, including the geometric baseline. |
| [anchor-contributions.csv](anchor-contributions.csv) | Alternative exterior counting data from the interior triple catalogue: 602 open-interval and 1894 fixed-anchor contributions, grouped by interval or divisor. `later_chords` is j−2. |
| [anchor-coefficients.csv](anchor-coefficients.csv) | All exterior moment coefficients and X/n, reconstructed symbolically from the anchor contributions and five interior planes. |

The anchor algorithm groups the eligible interior triples by their first three arcs. It reduces the calculation to 93 projected lines and 1,186 special anchors, and counts subsets of distinct completion maps. Every line contribution has lattice divisor six; the opposite endpoint phases cancel. The two CSVs are produced by `experiments/2026-12-22-exterior-anchor-coefficients.py --output <directory>` and agree coefficient by coefficient with the independent exterior coefficient table. The generated Lean certificate `ElementaryAnchorRows.lean` checks this cancellation and the formula for every allowed dilation.

## Reading the equations

For a configuration of j chords, the variables are the first 2j−1 consecutive
arcs in the endpoint order of the paper. The final arc is 1 minus their sum.
Each row of the column `rref` is a rational equation, written as comma-separated
coefficients followed by its right-hand side. Semicolons separate the equations.
Their solution is restricted to the open simplex where every arc is positive.
The column `dimension` gives the affine dimension before restricting to that
simplex. IDs are local to a table, side and chord count.

For example, when j=3, `1,-1,0,0,0,0` means g₁−g₂=0.
A fixed arc of denominator d contributes one point exactly when d divides n.

The contribution tables also give the signed integer `weight` and the
divisor and (for lines) the strict parameter interval `lower,upper`.
A one-dimensional row with divisor D and interval (α,β) contributes

```text
weight * [D divides n] * (ceil(n*β) - floor(n*α) - 1).
```

A zero-dimensional row contributes its weight times the divisor indicator.
An interior two-dimensional row contributes its weight times
`[2 divides n] * binomial(n/2-1, 2)`. Interior centre corrections,
exterior excluded or overlapping points and isolated points are explicitly
identified by the `reason` column. For exterior j=3, add the separate
reflection/excenter count divided by n,

```text
3*n^2/16 - 2*n + 13/4 + (7/4)*[4 divides n] + 2*[6 divides n].
```

Coefficient rows are multiplied by `[divisor divides n]`. In the
exterior table all rows are for even n; the divisor 1 is therefore the
constant indicator. The interior table contains both odd and even n.

## Reproduction and independent check

From the repository root, run the paper's [reproduce.sh](../reproduce.sh)
with an output directory. It first regenerates the rotation-chain and arc
catalogues, then obtains the contribution and coefficient tables, then
calls the checker.

The portable checker below requires only standard Python (3.10+), without
NumPy, the original generation modules or binary data.

```bash
python3 papers/15-elementary-polygon-intersections/certificates/verify.py
```

It checks counts and rational row-echelon representations, reconstructs
point denominators and primitive line directions and their strict intervals,
recomputes each moment on each residue class (periods 2520, 2520, 840, 60, 60),
and checks the final alternating-subset identities for I and X on period
2520, including the odd-order pair count and the divisor-2 correction of
the unified exterior formula. Any alternative Bezout normalization of the line parameter gives the
same interval count because the origins differ by an integral shift after
an allowed dilation.

The proof of why every configuration occurs in the catalogues is §§2–7.
The geometric enumeration and the construction of the signed weights are
performed by the reproduction scripts; the portable checker independently
verifies the exported affine and arithmetic data and their aggregation.
