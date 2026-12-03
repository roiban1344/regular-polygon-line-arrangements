import PolygonLines
import PolygonLines.L3
import PolygonLines.L2Data
import PolygonLines.LJ
import PolygonLines.ExtPoly
import PolygonLines.ClassChecks
import PolygonLines.Exterior24
import PolygonLines.XK
import PolygonLines.MainProof
import PolygonLines.ExteriorProof

/-!
# The whole formalization, with the kernel checks of the data

`PolygonLines` (the default target) contains the general theorems and the search for three lines.
This target adds the kernel checks of the unions of the pieces (`U3Data` … `U7Data`), the steps
(`SVData`, `S4Data` … `S8Data`) and the identities on the residue classes modulo `2520` (`ClassData`),
and the final theorems. Building it takes several hours (see the README).
-/
