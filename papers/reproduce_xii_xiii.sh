#!/usr/bin/env bash
# Exact reproduction of the finite tables used by Papers XII and XIII.
# All generated files are written under a fresh temporary directory.
set -euo pipefail
repo=$(cd -- "$(dirname -- "${BASH_SOURCE[0]}")/.." && pwd)
python=${PYTHON:-python3}
cxx=${CXX:-c++}
work=$(mktemp -d)
mkdir -p "$work/experiments" "$work/data" "$work/cla"
echo "Reproduction directory: $work"
programs=(rational-radius-classification rational-radius-coordinate-fields
          real-cyclotomic-intersections cyclotomic-parameter-counts
          weil-coordinate-types weil-gauss-jacobi-sums weil-curve-realizations
          inverse-character-sums fermat-newton-chords prime-fermat-energy
          composite-fermat-picard semiregular-defects
          semiregular-local-interactions semiregular-interaction-moments)
for name in "${programs[@]}"; do
    cp "$repo/experiments/2026-12-20-$name.py" "$work/experiments/"
done
cp "$repo/cla/formula.py" "$repo/cla/__init__.py" "$work/cla/"
cp "$repo/data/fermat-exceptional-characters.csv" "$work/data/"
export PYTHONPATH="$work"
export OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1
run() {
    local name=$1
    shift
    echo "Checking $name"
    "$python" "$work/experiments/2026-12-20-$name.py" "$@"
}
"$cxx" -O3 -std=c++17 "$repo/experiments/2026-12-20-cyclotomic-four-point-fields.cpp" -o "$work/four-fields"
run rational-radius-classification --enumerator "$work/four-fields"
run rational-radius-coordinate-fields
run weil-coordinate-types
run weil-gauss-jacobi-sums
run weil-curve-realizations
run inverse-character-sums
run fermat-newton-chords
run prime-fermat-energy
run composite-fermat-picard
run semiregular-defects
run semiregular-local-interactions
run semiregular-interaction-moments
outputs=(rational-radius-primitive-pairs rational-radius-coefficients rational-radius-coordinate-classes
         weil-coordinate-geometric-types weil-coordinate-character-sums weil-ordinary-surface-curves
         inverse-gauss-orders inverse-jacobi-characters fermat-newton-chord-counts
         prime-fermat-energy fermat-energy-exceptional-primes fermat-prime-power-picard
         fermat-composite-picard semiregular-defect-norms semiregular-relation-orbits
         semiregular-interaction-summary semiregular-interaction-distributions semiregular-interaction-moments)
for name in "${outputs[@]}"; do
    cmp "$repo/data/$name.csv" "$work/data/$name.csv"
    echo "$name.csv matches"
done
"$python" "$repo/papers/verify_publication.py"
echo "All ${#outputs[@]} CSVs match."
