import PolygonLines.U3Data.Src0
import PolygonLines.U3Data.Src1
import PolygonLines.U3Data.Src2
import PolygonLines.U3Data.Src3
import PolygonLines.U3Data.Src4
import PolygonLines.U3Data.Data
import PolygonLines.Union3

/-! Source entries of the leaves. -/

namespace PolygonLines.FL

def U3src : List (List SrcEnt) := U3src0 ++ U3src1 ++ U3src2 ++ U3src3 ++ U3src4

theorem U3_cover : coverOK U3u U3src = true := by decide +kernel

end PolygonLines.FL
