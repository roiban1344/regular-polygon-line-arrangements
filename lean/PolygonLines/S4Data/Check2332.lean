import PolygonLines.S4Data.Data
import PolygonLines.SVData.Global

/-! Kernel checks of step 4, 2332 to 2376. -/

namespace PolygonLines.FL

theorem S4_A_2332 : (chunk ((covOf U3u U3es U3is).zip S4A) 2332 2376).all (fun x => aOK 4 SVG SVGT SV SVF SVFT (nonPts SV SVF) (pts SV SVF) x.1 x.2) = true := by decide +kernel

end PolygonLines.FL
