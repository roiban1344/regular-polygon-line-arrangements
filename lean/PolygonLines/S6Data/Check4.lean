import PolygonLines.S6Data.Data
import PolygonLines.SVData.Global
import PolygonLines.U5Data.CntDefs

/-! Kernel checks of step 6, 4 to 6. -/

namespace PolygonLines.FL

theorem S6_A_4 : (chunk ((covOf U5u U5es U5is).zip S6A) 4 6).all (fun x => aOK 6 SVG SVGT SV SVF SVFT (nonPts SV SVF) (pts SV SVF) x.1 x.2) = true := by decide +kernel

end PolygonLines.FL
