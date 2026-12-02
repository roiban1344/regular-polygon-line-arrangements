import PolygonLines.S5Data.Data
import PolygonLines.SVData.Global
import PolygonLines.U4Data.CntDefs

/-! Kernel checks of step 5, 63 to 84. -/

namespace PolygonLines.FL

theorem S5_A_63 : (chunk ((covOf U4u U4es U4is).zip S5A) 63 84).all (fun x => aOK 5 SVG SVGT SV SVF SVFT (nonPts SV SVF) (pts SV SVF) x.1 x.2) = true := by decide +kernel

end PolygonLines.FL
