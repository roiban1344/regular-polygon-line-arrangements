import PolygonLines.U6Data.Iso0
import PolygonLines.U6Data.Tgt0

/-! The union data (generated). -/

namespace PolygonLines.FL

def U6C : List CElem := []

def U6coef : List Int := []

def U6iso : List (List Int × Nat × Nat × List (Int × List Int)) := (U6I0).map IsoPt.toTuple

def U6tgt : List (Nat × Nat × List (Int × List Int)) := (U6T0).map TgtEnt.toTuple

def U6u : UnionData := ⟨11, U6C, U6coef, U6iso⟩

end PolygonLines.FL
