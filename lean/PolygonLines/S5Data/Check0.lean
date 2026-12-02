import PolygonLines.S5Data.Data
import PolygonLines.SVData.Global
import PolygonLines.U4Data.CntDefs

/-! Kernel checks of step 5, 0 to 2. -/

namespace PolygonLines.FL

theorem S5_A_0 : (chunk ((covOf U4u U4es U4is).zip S5A) 0 2).all (fun x => aOK 5 SVG SVGT SV SVF SVFT (nonPts SV SVF) (pts SV SVF) x.1 x.2) = true := by decide +kernel

end PolygonLines.FL
