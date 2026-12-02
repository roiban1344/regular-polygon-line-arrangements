import PolygonLines.S8Data.Data
import PolygonLines.SVData.Global
import PolygonLines.U7Data.CntDefs

/-! Kernel checks of step 8, 0 to 10. -/

namespace PolygonLines.FL

theorem S8_A_0 : (chunk ((covOf U7u U7es U7is).zip S8A) 0 10).all (fun x => aOK 8 SVG SVGT SV SVF SVFT (nonPts SV SVF) (pts SV SVF) x.1 x.2) = true := by decide +kernel

end PolygonLines.FL
