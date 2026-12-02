import PolygonLines.S7Data.Data
import PolygonLines.SVData.Global
import PolygonLines.U6Data.CntDefs

/-! Kernel checks of step 7, 29 to 58. -/

namespace PolygonLines.FL

theorem S7_A_29 : (chunk ((covOf U6u U6es U6is).zip S7A) 29 58).all (fun x => aOK 7 SVG SVGT SV SVF SVFT (nonPts SV SVF) (pts SV SVF) x.1 x.2) = true := by decide +kernel

end PolygonLines.FL
