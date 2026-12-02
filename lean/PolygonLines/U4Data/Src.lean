import PolygonLines.U4Data.Src0
import PolygonLines.U4Data.Src1
import PolygonLines.U4Data.Data
import PolygonLines.S4Data.Data
import PolygonLines.SVData.Data
import PolygonLines.Cover
import PolygonLines.U3Data.CntData

/-! Source entries of the leaves of step 4. -/

namespace PolygonLines.FL

def U4src : List (List SrcEnt) := U4src0 ++ U4src1

def U4leaves : List (List (List Int)) := (stepOut 4 (covOf U3u U3es U3is) S4A SVFT)

theorem U4_cover : coverOK U4u U4src = true := by decide +kernel

theorem U4_lens' : U4leaves.length = U4tgt.length ∧ U4leaves.length = U4src.length := by
  decide +kernel

end PolygonLines.FL
