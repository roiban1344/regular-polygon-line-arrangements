import PolygonLines.U3Data.Data

/-! Kernel checks of the union of the pieces of three lines (checkIso, 2000 to 2148). -/

namespace PolygonLines.FL

theorem U3_I_2000 : checkIso U3u 2000 2148 = true := by decide +kernel

end PolygonLines.FL
