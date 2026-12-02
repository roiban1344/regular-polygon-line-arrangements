import PolygonLines.U3Data.Data

/-! Kernel checks of the union of the pieces of three lines (checkNotSup, 250 to 375). -/

namespace PolygonLines.FL

theorem U3_N_250 : checkNotSup U3u 250 375 = true := by decide +kernel

end PolygonLines.FL
