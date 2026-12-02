import PolygonLines.U3Data.Cnt0
import PolygonLines.U3Data.Cnt1
import PolygonLines.U3Data.Cnt2
import PolygonLines.U3Data.Cnt3
import PolygonLines.U3Data.Cnt4
import PolygonLines.U3Data.CntI0
import PolygonLines.U3Data.CntI1
import PolygonLines.U3Data.CntI2
import PolygonLines.U3Data.CntI3
import PolygonLines.U3Data.CntI4
import PolygonLines.U3Data.Data
import PolygonLines.Step

/-! The counting data of the union U3. -/

namespace PolygonLines.FL

def U3es : List CntEntry := U3N0 ++ U3N1 ++ U3N2 ++ U3N3 ++ U3N4

def U3is : List CntEntry := U3M0 ++ U3M1 ++ U3M2 ++ U3M3 ++ U3M4

def U3H : List Int := [1, 0, 0, 1, -1, 0]

end PolygonLines.FL
