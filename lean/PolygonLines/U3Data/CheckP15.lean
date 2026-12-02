import PolygonLines.U3Data.Data

/-! Kernel checks of the union of the pieces of three lines (checkPairs, 15 to 27). -/

namespace PolygonLines.FL

theorem U3_P_15 : checkPairs U3u 15 27 = true := by decide +kernel

end PolygonLines.FL
