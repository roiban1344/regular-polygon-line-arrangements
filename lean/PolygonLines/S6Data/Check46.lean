import PolygonLines.S6Data.Data
import PolygonLines.SVData.Global
import PolygonLines.U5Data.CntDefs

/-! Kernel checks of step 6, 46 to 79. -/

namespace PolygonLines.FL

theorem S6_A_46 : (chunk ((covOf U5u U5es U5is).zip S6A) 46 79).all (fun x => aOK 6 SVG SVGT SV SVF SVFT (nonPts SV SVF) (pts SV SVF) x.1 x.2) = true := by decide +kernel

end PolygonLines.FL
