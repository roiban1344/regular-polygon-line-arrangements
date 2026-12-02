import PolygonLines.U5Data.Src0
import PolygonLines.U5Data.Data
import PolygonLines.S5Data.Data
import PolygonLines.SVData.Data
import PolygonLines.Cover
import PolygonLines.U4Data.CntData

/-! Source entries of the leaves of step 5. -/

namespace PolygonLines.FL

def U5src : List (List SrcEnt) := U5src0

def U5leaves : List (List (List Int)) := (stepOut 5 (covOf U4u U4es U4is) S5A SVFT)

theorem U5_cover : coverOK U5u U5src = true := by decide +kernel

theorem U5_lens' : U5leaves.length = U5tgt.length ∧ U5leaves.length = U5src.length := by
  decide +kernel

end PolygonLines.FL
