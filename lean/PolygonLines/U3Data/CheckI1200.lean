import PolygonLines.U3Data.Data

/-! Kernel checks of the union of the pieces of three lines (checkIso, 1200 to 1400). -/

namespace PolygonLines.FL

theorem U3_I_1200 : checkIso U3u 1200 1400 = true := by decide +kernel

end PolygonLines.FL
