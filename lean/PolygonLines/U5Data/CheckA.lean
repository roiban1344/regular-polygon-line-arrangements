import PolygonLines.U5Data.Data

/-! Kernel checks of the union of step 5 (elements, Möbius, isolated points). -/

namespace PolygonLines.FL

theorem U5_elems : checkElems U5u = true := by decide +kernel
theorem U5_sup : checkSup U5u = true := by decide +kernel
theorem U5_mob : checkMob U5u = true := by decide +kernel
theorem U5_isoSorted : checkIsoSorted U5u = true := by decide +kernel
theorem U5_N : checkNotSup U5u 0 10 = true := by decide +kernel
theorem U5_P : checkPairs U5u 0 10 = true := by decide +kernel

end PolygonLines.FL
