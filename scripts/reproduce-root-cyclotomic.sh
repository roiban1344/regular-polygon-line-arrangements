#!/usr/bin/env bash
# Reproduce Papers X and XI in a separate temporary directory and compare tables.
set -euo pipefail
repo=$(cd -- "$(dirname -- "${BASH_SOURCE[0]}")/.." && pwd)
python=${PYTHON:-python3}
cxx=${CXX:-c++}
case "${1:-all}" in
    root|cyclotomic|all) topic=${1:-all} ;;
    *) echo "Usage: $0 [root|cyclotomic|all]" >&2; exit 2 ;;
esac
work=$(mktemp -d)
mkdir -p "$work/verify" "$work/data"
cp "$repo"/verify/*.py "$repo"/verify/*.cpp "$work/verify/"
out=$work/data
echo "Reproduction directory: $work"
run() {
    local name=$1
    shift
    "$python" "$work/verify/$name.py" "$@"
}
if [[ $topic != cyclotomic ]]; then
    run ade_root_intersections --output "$out/ade-root-intersections.csv"
    run platonic_diagonal_intersections --output "$out/platonic-diagonal-intersections.csv" --radius-output "$out/platonic-intersection-radii.csv"
    run coxeter_intersections --output "$out/coxeter-intersection-orbits.csv" --local-output "$out/h4-parabolic-chord-pairs.csv" --ray-output "$out/h4-ray-intersections.csv"
    run h3_root_intersections --output "$out/h3-root-intersection-orbits.csv"
    run 120_cell_intersections --output "$out/120-cell-intersection-orbits.csv" --pair-output "$out/120-cell-anchor-pairs.csv"
    run rational_4_polytopes --output "$out/rational-4-polytope-intersection-orbits.csv"
    run dn_root_intersections --output "$out/dn-root-intersection-orbits.csv"
    "$python" - "$work" <<'PY'
import runpy
import sys
from pathlib import Path
runpy.run_path(str(Path(sys.argv[1])/'verify/coxeter_intersection_figures.py'))['summarize']()
PY
else
    cp "$repo/data/coxeter-intersection-orbits.csv" "$out/"
fi
if [[ $topic != root ]]; then
    run quadratic_affine_certificates
    run threefold_prime_local_relations --output "$out/threefold-prime-local-relations.csv"
    run e8_h4_projection --orbit-output "$out/e8-h4-projected-orbits.csv" --shell-output "$out/e8-h4-shell-incidences.csv" --subgroup-output "$out/e8-intersection-h4-orbits.csv"
    run cyclotomic_lifts --output "$out/cyclotomic-lift-base-counts.csv"
    run cyclotomic_parameter_counts --output "$out/cyclotomic-parameter-counts.csv" --primitive-output "$out/quadratic-parameter-minimal-polygons.csv"
    run real_cyclotomic_intersections --extended --output "$out/real-cyclotomic-intersection-counts.csv" --primitive-output "$out/real-cyclotomic-minimal-polygons.csv"
    run quadratic_cyclotomic_intersections --extended --output "$out/quadratic-cyclotomic-intersection-counts.csv" --primitive-output "$out/quadratic-cyclotomic-minimal-polygons.csv"
    run cubic_cyclotomic_intersections --output "$out/cubic-cyclotomic-intersection-counts.csv" --primitive-output "$out/cubic-cyclotomic-minimal-polygons.csv"
    run multiquadratic_cyclotomic_intersections --output "$out/multiquadratic-intersection-counts.csv" --primitive-output "$out/multiquadratic-minimal-polygons.csv" --coefficients "$out/multiquadratic-coefficients.csv"
    run prime_component_composition --extended --output "$out/prime-component-composition-counts.csv"
    run prime_component_composition --bicubic-only --output "$out/bicubic-cyclotomic-intersection-counts.csv"
    "$cxx" -O3 -std=c++17 "$work/verify/exponent_four_cyclotomic.cpp" -o "$work/exponent-four"
    (cd "$work" && ./exponent-four)
    run exponent_four_verification
    run twisted_cyclotomic_formula
    "$cxx" -O3 -std=c++17 "$work/verify/twisted_cyclotomic_trapezoids.cpp" -o "$work/twisted"
    for spec in "3 9 3" "3 7 5" "3 7 7" "3 6 9" "3 6 15" "3 5 21" "3 4 35"; do
        read -r lo hi q <<< "$spec"
        "$work/twisted" "$lo" "$hi" "$q"
    done | awk 'NR==1 || !/^m,/' > "$out/twisted-cyclotomic-trapezoids.csv"

    run squared_chord_ratio_proof
    run general_coefficient_field_moments
    run coprime_cyclotomic_formulas
    "$cxx" -O3 -std=c++17 "$work/verify/cyclotomic_four_point_fields.cpp" -o "$work/four-fields"
    mapfile -t denominators < <("$python" -c 'print(*[d for d in range(4,421) if 420%d==0], sep="\n")')
    "$work/four-fields" proper "${denominators[@]}" > "$out/nontrapezoid-field-proof.csv"
    "$python" - "$repo/data/coprime-cyclotomic-product-classes.csv" "$work" <<'PY'
import csv
import subprocess
import sys
from pathlib import Path
source, work = Path(sys.argv[1]), Path(sys.argv[2])
with source.open() as f, (work/'data/coprime-cyclotomic-product-classes.csv').open('w') as out:
    for i,row in enumerate(csv.DictReader(f)):
        factors = row['factors_including_auxiliary'].split(';')
        lines = subprocess.check_output([str(work/'four-fields'),'compose',row['polygon'],*factors],text=True).splitlines()
        assert len(lines) == 2
        if i == 0:
            out.write(lines[0]+'\n')
        out.write(lines[1]+'\n')
PY
    run fu_sevenfold
    run point_density_histogram --degrees 12 30 --output "$out/polygon-12-30-mixed-density.csv"
fi
files=("$out"/*.csv)
for f in "${files[@]}"; do
    cmp "$f" "$repo/data/${f##*/}"
done
echo "Verified ${#files[@]} CSV files byte for byte."
"$python" "$repo/papers/10-root-polytope-intersections/certificates/verify_scope.py"
