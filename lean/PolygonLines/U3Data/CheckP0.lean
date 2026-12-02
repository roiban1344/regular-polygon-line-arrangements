import PolygonLines.U3Data.Data

/-! Kernel checks of the union of the pieces of three lines (checkPairs, 0 to 15). -/

namespace PolygonLines.FL

theorem U3_P_0 : checkPairs U3u 0 15 = true := by decide +kernel

end PolygonLines.FL
