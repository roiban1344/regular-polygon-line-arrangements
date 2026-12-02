import PolygonLines.U3Data.Data

/-! Kernel checks of the union of the pieces of three lines (checkNotSup, 125 to 250). -/

namespace PolygonLines.FL

theorem U3_N_125 : checkNotSup U3u 125 250 = true := by decide +kernel

end PolygonLines.FL
