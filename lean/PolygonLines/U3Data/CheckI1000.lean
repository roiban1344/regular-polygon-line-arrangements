import PolygonLines.U3Data.Data

/-! Kernel checks of the union of the pieces of three lines (checkIso, 1000 to 1200). -/

namespace PolygonLines.FL

theorem U3_I_1000 : checkIso U3u 1000 1200 = true := by decide +kernel

end PolygonLines.FL
