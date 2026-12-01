# Lines through the vertices of a regular polygon

*Work in progress; not yet released.*

Draw the line through every pair of vertices of a regular $n$-gon. This repository collects papers on the points where these lines meet, inside and outside the polygon, each with its verification scripts and a Lean 4 formalization where one exists.

| Paper | Main statement | Status |
|---|---|---|
| I | The number of intersection points for even $n$ (OEIS A146212), with the edges and bounded regions (A344899, A344857) | draft in English: `papers/01-even-polygons/en/` |
| II | Galois conjugation of multiple points; points that stay inside the circle under every conjugation | in preparation |

## Lean

The incidence part of Paper I (lines through points of the unit circle, and the invariance under relabelling the vertices by $k\mapsto uk$) is formalized in `lean/`. `lean/Check.lean` prints the statements and their axioms. The main statement of Paper I is stated as `PolygonLines.MainStatement` and not yet proved in Lean. The claims and their status are listed in [CLAIMS.md](CLAIMS.md).

## Figures

`python3 scripts/figures.py` (needs numpy and matplotlib) writes the figures in `figures/`. `scripts/build-papers.sh` builds the PDFs with the TeX Live image used in CI.

## License

The Lean code and the scripts are licensed under the [Apache License 2.0](LICENSE).
The papers, the figures and the documents are licensed under [CC BY 4.0](LICENSE-CC-BY-4.0).
