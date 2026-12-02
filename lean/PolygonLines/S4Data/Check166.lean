import PolygonLines.S4Data.Data
import PolygonLines.SVData.Global

/-! Kernel checks of step 4, 166 to 170. -/

namespace PolygonLines.FL

theorem S4_A_166 : (chunk ((covOf U3u U3es U3is).zip S4A) 166 170).all (fun x => aOK 4 SVG SVGT SV SVF SVFT (nonPts SV SVF) (pts SV SVF) x.1 x.2) = true := by decide +kernel

end PolygonLines.FL
