import PolygonLines.U6Data.Src0
import PolygonLines.U6Data.Data
import PolygonLines.S6Data.Data
import PolygonLines.SVData.Data
import PolygonLines.Cover
import PolygonLines.U5Data.CntData

/-! Source entries of the leaves of step 6. -/

namespace PolygonLines.FL

def U6src : List (List SrcEnt) := U6src0

def U6leaves : List (List (List Int)) := (stepOut 6 (covOf U5u U5es U5is) S6A SVFT)

theorem U6_cover : coverOK U6u U6src = true := by decide +kernel

theorem U6_lens' : U6leaves.length = U6tgt.length ∧ U6leaves.length = U6src.length := by
  decide +kernel

end PolygonLines.FL
