#!/usr/bin/env bash
# Rebuild the published classification using Paper XV's substitution proof.
# The public checkout is read only. All object files go to a fresh temp tree.
set -euo pipefail
here=$(cd -- "$(dirname -- "${BASH_SOURCE[0]}")" && pwd)
if [[ ${1:-} != --inside-lake ]]; then
    cd "$here/../../lean"
    export LEAN_NUM_THREADS=1
    exec lake env bash "$here/check-elementary-catalogue.sh" --inside-lake "$@"
fi
shift
geometry_only=false
if [[ ${1:-} == --geometry ]]; then
    geometry_only=true
    shift
fi
source_repo=${1:-"$here/../.."}
build=$(mktemp -d)
trap 'rm -rf -- "$build"' EXIT
python3 "$here/prepare_elementary_catalogue.py" "$source_repo" "$build"
# Use source snapshots and dependency library paths from lake env. In
# particular, exclude the source checkout's and Lean project's own .olean files.
IFS=: read -r -a paths <<< "${LEAN_PATH:-}"
export LEAN_PATH="$build"
for path in "${paths[@]}"; do
    case "$path" in
        */.lake/packages/*) export LEAN_PATH="$LEAN_PATH:$path" ;;
    esac
done
for file in RotationChains RotationChainsPrimeAvoidance TripleChordRigidity ElementarySubstitution ElementaryCatalogue ElementaryChordGeometry ElementaryArcCounting ElementaryArcGeometry; do
    cp "$here/$file.lean" "$build/"
done
cd "$build"
for file in RotationChains RotationChainsPrimeAvoidance TripleChordRigidity ElementarySubstitution ElementaryCatalogueData; do
    lean -o "$file.olean" "$file.lean"
done
while IFS= read -r module; do
    echo "Checking PolygonLines.$module through the elementary substitution"
    lean -o "PolygonLines/$module.olean" "PolygonLines/$module.lean"
    if [[ "$geometry_only" == true && "$module" == Galois ]]; then
        break
    fi
done < modules.txt
lean -o ElementaryChordGeometry.olean ElementaryChordGeometry.lean
lean -o ElementaryArcCounting.olean ElementaryArcCounting.lean
lean -o ElementaryArcGeometry.olean ElementaryArcGeometry.lean
if [[ "$geometry_only" == false ]]; then
    lean ElementaryCatalogue.lean
fi
