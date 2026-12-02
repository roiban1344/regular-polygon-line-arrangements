import PolygonLines.U3Data.Data

/-! Kernel checks of the union of the pieces of three lines (checkIso, 1400 to 1600). -/

namespace PolygonLines.FL

theorem U3_I_1400 : checkIso U3u 1400 1600 = true := by decide +kernel

end PolygonLines.FL
