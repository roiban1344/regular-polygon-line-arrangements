import PolygonLines.U3Data.Data

/-! Kernel checks of the union of the pieces of three lines (checkIso, 1800 to 2000). -/

namespace PolygonLines.FL

theorem U3_I_1800 : checkIso U3u 1800 2000 = true := by decide +kernel

end PolygonLines.FL
