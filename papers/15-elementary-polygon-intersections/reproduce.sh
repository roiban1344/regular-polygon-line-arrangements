#!/usr/bin/env bash
# Reconstruct the arc families and the two formulas without the historical
# PR table or the previously generated external catalogue as inputs.
set -euo pipefail
root=$(cd -- "$(dirname -- "${BASH_SOURCE[0]}")/../.." && pwd)
cd "$root"
output=${1:-$(mktemp -d)}
mkdir -p "$output"
output=$(cd -- "$output" && pwd)
python_bin=$(command -v "${M6_PYTHON:-python3}")
run() {
    # Apply CPU and address-space limits to each exact calculation.
    env PYTHONPATH="$root" OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 \
      nice -n 10 "$python_bin" -c 'import resource,runpy,sys; resource.setrlimit(resource.RLIMIT_AS,(2*1024**3,2*1024**3)); resource.setrlimit(resource.RLIMIT_CPU,(900,900)); sys.argv=sys.argv[1:]; runpy.run_path(sys.argv[0],run_name="__main__")' "$@"
}
run experiments/2026-12-21-angular-families.py --derive "$output"
run experiments/2026-12-20-pr-direct.py --cache "$output/interior.pkl" \
      --output "$output/interior-coefficients.csv" \
      --certificate-output "$output/interior-contributions.csv" | tee "$output/interior-count.log"
run experiments/2026-12-21-elementary-geometry.py --catalogue "$output/exterior.pkl" \
      --counts-only --output "$output/exterior-coefficients.csv" \
      --certificate-output "$output/exterior-contributions.csv" | tee "$output/exterior-count.log"
run papers/15-elementary-polygon-intersections/certificates/export.py "$output"
run experiments/2026-12-22-elementary-boundary-cancellation.py "$output"
run experiments/2026-12-22-elementary-sparse-coefficients.py --catalogue "$output"
run papers/15-elementary-polygon-intersections/certificates/verify.py "$output"
run experiments/2026-12-22-exterior-anchor-coefficients.py \
      --catalogue "$output" --output "$output" | tee "$output/anchor-count.log"
for reference in "$root/papers/15-elementary-polygon-intersections/certificates/"*.csv; do
    cmp "$reference" "$output/${reference##*/}"
    echo "${reference##*/} matches"
done
printf '\nReconstructed formula certificates: %s\n' "$output"
