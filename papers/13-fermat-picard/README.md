# Paper XIII — Geometric Picard numbers of Fermat surfaces

[English PDF](en/fermat-picard-en.pdf) · [日本語 PDF](ja/fermat-picard-ja.pdf)

The main theorem classifies preservation of the geometric Picard number for every degree at least four and every good prime. Further results give additive-energy formulas, odd prime-power and twice-prime counts, the local-valuation expansion of the semiregular correction, and Newton slopes. The paper uses the classical Jacobi-sum criterion.

From the repository root, with Python 3.10 or later and a C++17 compiler:

```bash
python3 -m pip install sympy==1.14.0 python-flint==0.8.0 matplotlib
bash papers/reproduce_xii_xiii.sh
python3 papers/verify_publication.py
python3 papers/13-fermat-picard/make_figures.py
```

The reproduction compares all eighteen CSVs for Papers XII and XIII. The independent standard-library checker verifies the preservation criterion in 1,614 cases and directly enumerates the pure indices in 135 smaller cases. Local valuation data include odd Frobenius orders through 101. Those finite checks supplement the general proofs.

The following Lean commands, from the `lean/` directory, verify the energy bijections, the reflected one-defect bound and the order-three opposite-pair identity.

```bash
for module in FermatEnergy FermatPrimeBound FermatOrderThree; do
    lake env lean "../papers/formalization/$module.lean"
done
```

The classical cohomological and Fourier ingredients and the rest of the general counting proofs are presented in the paper. Compile the TeX source three times with LuaLaTeX (with LuaTeX-ja for Japanese).
