import PolygonLines.U3Data.Data

/-! Kernel checks of the union of the pieces of three lines (checkIso, 400 to 600). -/

namespace PolygonLines.FL

theorem U3_I_400 : checkIso U3u 400 600 = true := by decide +kernel

end PolygonLines.FL
