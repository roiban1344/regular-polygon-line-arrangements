# Paper XV — An elementary derivation of intersection formulas

[English PDF](en/elementary-intersections-en.pdf) · [日本語 PDF](ja/elementary-intersections-ja.pdf)

Sections 2–5 give geometric and elementary algebraic proofs, sufficient for both formulas when the degree is not divisible by six. In all degrees the proof reduces the geometry to integer direction labels and rational arc lengths. The remaining finite calculations enumerate minimal closed chains and angular families, retain admissible arc pieces, remove overlaps and count their lattice points. Section 8 derives the exterior coefficients also from interior triples using the anchor correspondence, and explains the cancellation of periodic boundary phases. The two-group construction accounts for the coefficients at divisors 90 and 210 and recovers 1,872 fixed exterior triple lists from 104 interior partitions. The classification and arithmetic are computer-assisted. The Poonen–Rubinstein interior formula and Paper I's exterior formula provide independent checks.

## Reproduce the results

From the repository root, use Python 3.10 or later with NumPy and SymPy.

```bash
python3 -m pip install numpy sympy==1.14.0 matplotlib
M6_PYTHON=python3 bash papers/15-elementary-polygon-intersections/reproduce.sh
python3 papers/15-elementary-polygon-intersections/certificates/verify.py
```

The reconstruction generates its own 107 chains, 118 angular families, 7,642 raw triple pieces, 13,161 retained pieces and all eleven CSV tables in a temporary directory. The certificates are described [here](certificates/README.md). Every CSV is compared with the distributed file. The independent residue calculation and the geometric boundary-phase calculation check the same coefficients, and the fixed-triple construction compares all its arc lists.

For the figures, run `python3 papers/15-elementary-polygon-intersections/make_figures.py`. Compile either TeX source three times using LuaLaTeX (with LuaTeX-ja for the Japanese version).

## Lean

Use the Lean toolchain and Mathlib version specified in the repository's `lean/` directory. The checker builds the fixed Paper I source revision in a temporary directory, with the new prime-avoidance substitution proof, and compares all 107 and 118 rows. It also checks the hexagon compression, the arc maps, the boundary cancellation, the anchor moments, the grouped moment coefficients and the final arithmetic formulas.

```bash
cd lean
LEAN_NUM_THREADS=1 lake env bash ../papers/formalization/check-elementary-release.sh "$PWD/.."
```

The checkout must include the public history at revision `7354673b70eda639492b9c547f75772553763c50`. The representative theorem names and remaining proofs are listed in Section 10. The finite affine enumeration, overlap-weight generation and final geometric interpretation of some counts remain in the paper and the exact Python code.
