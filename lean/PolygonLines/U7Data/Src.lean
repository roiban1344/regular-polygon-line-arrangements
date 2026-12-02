import PolygonLines.U7Data.Src0
import PolygonLines.U7Data.Data
import PolygonLines.S7Data.Data
import PolygonLines.SVData.Data
import PolygonLines.Cover
import PolygonLines.U6Data.CntData

/-! Source entries of the leaves of step 7. -/

namespace PolygonLines.FL

def U7src : List (List SrcEnt) := U7src0

def U7leaves : List (List (List Int)) := (stepOut 7 (covOf U6u U6es U6is) S7A SVFT)

theorem U7_cover : coverOK U7u U7src = true := by decide +kernel

theorem U7_lens' : U7leaves.length = U7tgt.length ∧ U7leaves.length = U7src.length := by
  decide +kernel

end PolygonLines.FL
