import PolygonLines.U3Data.Data

/-! Kernel checks of the union of the pieces of three lines (checkPairs, 27 to 45). -/

namespace PolygonLines.FL

theorem U3_P_27 : checkPairs U3u 27 45 = true := by decide +kernel

end PolygonLines.FL
