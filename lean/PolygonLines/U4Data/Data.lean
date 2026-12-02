import PolygonLines.U4Data.Elems0
import PolygonLines.U4Data.Elems1
import PolygonLines.U4Data.Iso0
import PolygonLines.U4Data.Iso1
import PolygonLines.U4Data.Tgt0
import PolygonLines.U4Data.Tgt1

/-! The union data (generated). -/

namespace PolygonLines.FL

def U4C : List CElem := U4E0 ++ U4E1

def U4coef : List Int := [1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,-3,-3,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1]

def U4iso : List (List Int × Nat × Nat × List (Int × List Int)) := (U4I0 ++ U4I1).map IsoPt.toTuple

def U4tgt : List (Nat × Nat × List (Int × List Int)) := (U4T0 ++ U4T1).map TgtEnt.toTuple

def U4u : UnionData := ⟨7, U4C, U4coef, U4iso⟩

end PolygonLines.FL
