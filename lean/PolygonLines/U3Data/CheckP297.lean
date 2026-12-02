import PolygonLines.U3Data.Data

/-! Kernel checks of the union of the pieces of three lines (checkPairs, 297 to 498). -/

namespace PolygonLines.FL

theorem U3_P_297 : checkPairs U3u 297 498 = true := by decide +kernel

end PolygonLines.FL
