import PolygonLines.S5Data.Data
import PolygonLines.SVData.Global
import PolygonLines.U4Data.CntDefs

/-! Kernel checks of step 5, 4 to 6. -/

namespace PolygonLines.FL

theorem S5_A_4 : (chunk ((covOf U4u U4es U4is).zip S5A) 4 6).all (fun x => aOK 5 SVG SVGT SV SVF SVFT (nonPts SV SVF) (pts SV SVF) x.1 x.2) = true := by decide +kernel

end PolygonLines.FL
