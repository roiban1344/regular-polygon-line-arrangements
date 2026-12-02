import PolygonLines.U3Data.Data

/-! Kernel checks of the union of the pieces of three lines (checkIso, 1600 to 1800). -/

namespace PolygonLines.FL

theorem U3_I_1600 : checkIso U3u 1600 1800 = true := by decide +kernel

end PolygonLines.FL
