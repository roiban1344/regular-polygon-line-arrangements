import PolygonLines.U3Data.Data

/-! Kernel checks of the union of the pieces of three lines (checkPairs, 157 to 192). -/

namespace PolygonLines.FL

theorem U3_P_157 : checkPairs U3u 157 192 = true := by decide +kernel

end PolygonLines.FL
