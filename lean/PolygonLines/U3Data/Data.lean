import PolygonLines.U3Data.Elems0
import PolygonLines.U3Data.Elems1
import PolygonLines.U3Data.Elems2
import PolygonLines.U3Data.Elems3
import PolygonLines.U3Data.Elems4
import PolygonLines.U3Data.Elems5
import PolygonLines.U3Data.Elems6
import PolygonLines.U3Data.Elems7
import PolygonLines.U3Data.Elems8
import PolygonLines.U3Data.Iso0
import PolygonLines.U3Data.Iso1
import PolygonLines.U3Data.Iso2
import PolygonLines.U3Data.Iso3
import PolygonLines.U3Data.Iso4
import PolygonLines.U3Data.Tgt0
import PolygonLines.U3Data.Tgt1
import PolygonLines.U3Data.Tgt2
import PolygonLines.U3Data.Tgt3
import PolygonLines.U3Data.Tgt4

/-! The union data (generated). -/

namespace PolygonLines.FL

def U3C : List CElem := U3E0 ++ U3E1 ++ U3E2 ++ U3E3 ++ U3E4 ++ U3E5 ++ U3E6 ++ U3E7 ++ U3E8

def U3coef : List Int := [0,0,0,0,0,0,1,1,1,1,1,1,0,1,1,1,1,1,1,1,1,0,1,1,1,1,1,1,1,1,0,0,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,0,0,1,1,1,1,1,1,0,0,-1,0,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,1,1,0,1,1,1,1,1,0,1,1,-2,-3,-1,-3,-1,-1,-3,-1,-1,-1,-1,-3,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-2,-1,-1,-1,-1,-1,-2,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-2,-1,-1,-1,-1,-1,-1,-1,-1,-1,-2,-1,-1,-2,-1,-1,-2,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-2,-1,-1,-1,-2,-1,-1,-1,-1,-1,-1,-1,-1,-1,-2,-1,-2,-1,-1,-2,-1,-1,-1,-1,-1,-1,-2,-1,-1,-2,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-2,-1,-1,-2,-1,-2,-1,-1,-1,-1,-1,-2,-1,-1,-2,-1,0,0,-1,-1,-1,-1]

def U3iso : List (List Int × Nat × Nat × List (Int × List Int)) := (U3I0 ++ U3I1 ++ U3I2 ++ U3I3 ++ U3I4).map IsoPt.toTuple

def U3tgt : List (Nat × Nat × List (Int × List Int)) := (U3T0 ++ U3T1 ++ U3T2 ++ U3T3 ++ U3T4).map TgtEnt.toTuple

def U3u : UnionData := ⟨5, U3C, U3coef, U3iso⟩

end PolygonLines.FL
