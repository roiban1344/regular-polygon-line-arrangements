import PolygonLines.U5Data.Elems0
import PolygonLines.U5Data.Iso0
import PolygonLines.U5Data.Tgt0

/-! The union data (generated). -/

namespace PolygonLines.FL

def U5C : List CElem := U5E0

def U5coef : List Int := [1,1,1,1,1,1,1,1,-1,-1]

def U5iso : List (List Int × Nat × Nat × List (Int × List Int)) := (U5I0).map IsoPt.toTuple

def U5tgt : List (Nat × Nat × List (Int × List Int)) := (U5T0).map TgtEnt.toTuple

def U5u : UnionData := ⟨9, U5C, U5coef, U5iso⟩

end PolygonLines.FL
