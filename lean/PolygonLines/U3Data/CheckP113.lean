import PolygonLines.U3Data.Data

/-! Kernel checks of the union of the pieces of three lines (checkPairs, 113 to 133). -/

namespace PolygonLines.FL

theorem U3_P_113 : checkPairs U3u 113 133 = true := by decide +kernel

end PolygonLines.FL
