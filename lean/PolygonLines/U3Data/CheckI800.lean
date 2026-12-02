import PolygonLines.U3Data.Data

/-! Kernel checks of the union of the pieces of three lines (checkIso, 800 to 1000). -/

namespace PolygonLines.FL

theorem U3_I_800 : checkIso U3u 800 1000 = true := by decide +kernel

end PolygonLines.FL
