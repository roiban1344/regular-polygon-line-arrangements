import PolygonLines.U3Data.Data

/-! Kernel checks of the union of the pieces of three lines (checkPairs, 228 to 255). -/

namespace PolygonLines.FL

theorem U3_P_228 : checkPairs U3u 228 255 = true := by decide +kernel

end PolygonLines.FL
