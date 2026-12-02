import PolygonLines.U3Data.Data

/-! Kernel checks of the union of the pieces of three lines (checkPairs, 255 to 289). -/

namespace PolygonLines.FL

theorem U3_P_255 : checkPairs U3u 255 289 = true := by decide +kernel

end PolygonLines.FL
