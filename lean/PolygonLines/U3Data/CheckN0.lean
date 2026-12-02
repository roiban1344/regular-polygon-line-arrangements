import PolygonLines.U3Data.Data

/-! Kernel checks of the union of the pieces of three lines (checkNotSup, 0 to 125). -/

namespace PolygonLines.FL

theorem U3_N_0 : checkNotSup U3u 0 125 = true := by decide +kernel

end PolygonLines.FL
