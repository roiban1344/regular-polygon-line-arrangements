#!/usr/bin/env bash
# Run inside lake env, with LEAN_NUM_THREADS=1. A public base checkout holding
# the fixed Paper I revision is the first argument.
set -euo pipefail
here=$(cd -- "$(dirname -- "${BASH_SOURCE[0]}")" && pwd)
source_repo=${1:-"$here/../.."}
bash "$here/check-elementary-catalogue.sh" --inside-lake "$source_repo"
build=$(mktemp -d)
trap 'rm -rf -- "$build"' EXIT
modules=(RotationChains RotationChainsPrimeAvoidance PrimePolygonNormalForm PrimePolygonGrid
         HexagonChains HexagonCompression ElementaryArcCounting ElementaryThreeChordSorting
         ElementaryExteriorPencils ElementaryAnchorCounting ElementaryBoundaryCancellation
         ElementaryAnchorIntervals ElementaryAnchorRows ElementaryCountCore ElementaryCountFinalCore
         ElementaryCountRows ElementaryCountFinal ElementaryCountFormulas)
for name in "${modules[@]}"; do
    cp "$here/$name.lean" "$build/"
done
IFS=: read -r -a paths <<< "${LEAN_PATH:-}"
export LEAN_PATH="$build"
for path in "${paths[@]}"; do
    case "$path" in */.lake/packages/*) export LEAN_PATH="$LEAN_PATH:$path" ;; esac
done
cd "$build"
for name in "${modules[@]}"; do
    lean -o "$name.olean" "$name.lean"
done
