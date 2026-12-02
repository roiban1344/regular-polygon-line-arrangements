import PolygonLines.U3Data.Data

/-! Kernel checks of the union of the pieces of three lines (checkPairs, 92 to 113). -/

namespace PolygonLines.FL

theorem U3_P_92 : checkPairs U3u 92 113 = true := by decide +kernel

end PolygonLines.FL
