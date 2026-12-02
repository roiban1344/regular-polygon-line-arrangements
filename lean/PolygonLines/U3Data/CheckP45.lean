import PolygonLines.U3Data.Data

/-! Kernel checks of the union of the pieces of three lines (checkPairs, 45 to 64). -/

namespace PolygonLines.FL

theorem U3_P_45 : checkPairs U3u 45 64 = true := by decide +kernel

end PolygonLines.FL
