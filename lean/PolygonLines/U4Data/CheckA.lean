import PolygonLines.U4Data.Data

/-! Kernel checks of the union of step 4 (elements, Möbius, isolated points). -/

namespace PolygonLines.FL

theorem U4_elems : checkElems U4u = true := by decide +kernel
theorem U4_sup : checkSup U4u = true := by decide +kernel
theorem U4_mob : checkMob U4u = true := by decide +kernel
theorem U4_isoSorted : checkIsoSorted U4u = true := by decide +kernel
theorem U4_N : checkNotSup U4u 0 78 = true := by decide +kernel
theorem U4_P : checkPairs U4u 0 78 = true := by decide +kernel

end PolygonLines.FL
