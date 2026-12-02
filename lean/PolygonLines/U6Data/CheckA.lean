import PolygonLines.U6Data.Data

/-! Kernel checks of the union of step 6 (elements, Möbius, isolated points). -/

namespace PolygonLines.FL

theorem U6_elems : checkElems U6u = true := by decide +kernel
theorem U6_sup : checkSup U6u = true := by decide +kernel
theorem U6_mob : checkMob U6u = true := by decide +kernel
theorem U6_isoSorted : checkIsoSorted U6u = true := by decide +kernel
theorem U6_N : checkNotSup U6u 0 0 = true := by decide +kernel
theorem U6_P : checkPairs U6u 0 0 = true := by decide +kernel

end PolygonLines.FL
