import PolygonLines.U3Data.Data

/-! Kernel checks of the union of the pieces of three lines (checkPairs, 80 to 92). -/

namespace PolygonLines.FL

theorem U3_P_80 : checkPairs U3u 80 92 = true := by decide +kernel

end PolygonLines.FL
