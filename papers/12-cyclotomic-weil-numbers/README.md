# Paper XII — Rational squared radii and cyclotomic Weil numbers

[English PDF](en/cyclotomic-weil-numbers-en.pdf) · [日本語 PDF](ja/cyclotomic-weil-numbers-ja.pdf)

This paper classifies rational squared radii, reconstructs the chords through a cyclotomic coordinate, obtains nine prime-norm geometric isogeny types and characterizes the cyclotomic Weil numbers realizable up to rotation and scaling. The rational-radius catalogue uses an exact finite computation; Honda–Tate theory and the valuation criterion for Gauss and Jacobi sums are mathematical inputs, with references in the paper.

From the repository root, with Python 3.10 or later and a C++17 compiler:

```bash
python3 -m pip install sympy==1.14.0 python-flint==0.8.0
bash papers/reproduce_xii_xiii.sh
python3 papers/verify_publication.py
```

This reproduces the eighteen data tables for Papers XII and XIII and compares every CSV with the distributed version. The radius data list 79 primitive pairs, 40 count coefficients, 32 coordinate classes and nine geometric types. The inverse Gauss and Jacobi searches record the specified finite ranges. The chord-partner involution uses the algebraic Lean theorems of Paper XI. The arithmetic geometry in Paper XII is proved in the text using established theorems and the exact calculations.

Compile the TeX source three times with LuaLaTeX (with LuaTeX-ja for Japanese).
