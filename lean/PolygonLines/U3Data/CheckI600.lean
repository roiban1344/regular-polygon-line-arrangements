import PolygonLines.U3Data.Data

/-! Kernel checks of the union of the pieces of three lines (checkIso, 600 to 800). -/

namespace PolygonLines.FL

theorem U3_I_600 : checkIso U3u 600 800 = true := by decide +kernel

end PolygonLines.FL
