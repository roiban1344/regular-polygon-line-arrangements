import PolygonLines.U3Data.Data

/-! Kernel checks of the union of the pieces of three lines (checkNotSup, 375 to 498). -/

namespace PolygonLines.FL

theorem U3_N_375 : checkNotSup U3u 375 498 = true := by decide +kernel

end PolygonLines.FL
