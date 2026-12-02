import PolygonLines.U7Data.Iso0
import PolygonLines.U7Data.Tgt0

/-! The union data (generated). -/

namespace PolygonLines.FL

def U7C : List CElem := []

def U7coef : List Int := []

def U7iso : List (List Int × Nat × Nat × List (Int × List Int)) := (U7I0).map IsoPt.toTuple

def U7tgt : List (Nat × Nat × List (Int × List Int)) := (U7T0).map TgtEnt.toTuple

def U7u : UnionData := ⟨13, U7C, U7coef, U7iso⟩

end PolygonLines.FL
