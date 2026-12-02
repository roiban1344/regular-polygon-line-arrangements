import PolygonLines.U3Data.Data

/-! Kernel checks of the union of the pieces of three lines (checkPairs, 289 to 297). -/

namespace PolygonLines.FL

theorem U3_P_289 : checkPairs U3u 289 297 = true := by decide +kernel

end PolygonLines.FL
