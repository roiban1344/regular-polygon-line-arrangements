import PolygonLines.U3Data.Data

/-! Kernel checks of the union of the pieces of three lines (checkPairs, 64 to 80). -/

namespace PolygonLines.FL

theorem U3_P_64 : checkPairs U3u 64 80 = true := by decide +kernel

end PolygonLines.FL
