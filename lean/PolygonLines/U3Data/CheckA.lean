import PolygonLines.U3Data.Data

/-! Kernel checks of the union of the pieces of three lines (part A). -/

namespace PolygonLines.FL

theorem U3_elems : checkElems U3u = true := by decide +kernel
theorem U3_sup : checkSup U3u = true := by decide +kernel
theorem U3_mob : checkMob U3u = true := by decide +kernel
theorem U3_isoSorted : checkIsoSorted U3u = true := by decide +kernel

end PolygonLines.FL
