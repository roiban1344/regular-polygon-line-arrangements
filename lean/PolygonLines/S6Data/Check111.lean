import PolygonLines.S6Data.Data
import PolygonLines.SVData.Global
import PolygonLines.U5Data.CntDefs

/-! Kernel checks of step 6, 111 to 142. -/

namespace PolygonLines.FL

theorem S6_A_111 : (chunk ((covOf U5u U5es U5is).zip S6A) 111 142).all (fun x => aOK 6 SVG SVGT SV SVF SVFT (nonPts SV SVF) (pts SV SVF) x.1 x.2) = true := by decide +kernel

end PolygonLines.FL
