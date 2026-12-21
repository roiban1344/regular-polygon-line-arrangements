#!/usr/bin/env bash
# Build the PDFs of all papers with the TeX Live image used in CI (needs Docker).
#   scripts/build-papers.sh [papers/NN-slug/{en,ja} ...]
set -euo pipefail
cd "$(dirname "${BASH_SOURCE[0]}")/.."
dirs=("$@")
[ ${#dirs[@]} -gt 0 ] || dirs=(papers/*/en papers/*/ja)
for d in "${dirs[@]}"; do
  [ -d "$d" ] || continue
  docker run --rm --memory 2g --cpus 2 -u "$(id -u):$(id -g)" -e HOME=/tmp -v "$PWD":/w -w "/w/$d" \
    paperist/texlive-ja:latest sh -c 'for f in *-en.tex *-ja.tex; do
              [ -f "$f" ] || continue
      for i in 1 2; do lualatex -interaction=nonstopmode -halt-on-error "$f" >/dev/null; done
      lualatex -interaction=nonstopmode -halt-on-error "$f" >/dev/null || { tail -30 "${f%.tex}.log"; exit 1; }
      grep -E "Warning|Overfull|Underfull" "${f%.tex}.log" | grep -v "Underfull \\\\vbox" || true
    done'
  ls "$d"/*.pdf
done
