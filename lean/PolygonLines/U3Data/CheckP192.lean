import PolygonLines.U3Data.Data

/-! Kernel checks of the union of the pieces of three lines (checkPairs, 192 to 228). -/

namespace PolygonLines.FL

theorem U3_P_192 : checkPairs U3u 192 228 = true := by decide +kernel

end PolygonLines.FL
