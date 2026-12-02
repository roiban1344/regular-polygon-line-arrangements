import PolygonLines.U3Data.Data

/-! Kernel checks of the union of the pieces of three lines (checkPairs, 133 to 157). -/

namespace PolygonLines.FL

theorem U3_P_133 : checkPairs U3u 133 157 = true := by decide +kernel

end PolygonLines.FL
