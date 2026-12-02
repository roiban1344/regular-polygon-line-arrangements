import PolygonLines.U3Data.Data

/-! Kernel checks of the union of the pieces of three lines (checkIso, 200 to 400). -/

namespace PolygonLines.FL

theorem U3_I_200 : checkIso U3u 200 400 = true := by decide +kernel

end PolygonLines.FL
