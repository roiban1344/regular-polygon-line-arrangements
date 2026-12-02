import PolygonLines.U7Data.Data

/-! Kernel checks of the union of step 7 (elements, Möbius, isolated points). -/

namespace PolygonLines.FL

theorem U7_elems : checkElems U7u = true := by decide +kernel
theorem U7_sup : checkSup U7u = true := by decide +kernel
theorem U7_mob : checkMob U7u = true := by decide +kernel
theorem U7_isoSorted : checkIsoSorted U7u = true := by decide +kernel
theorem U7_N : checkNotSup U7u 0 0 = true := by decide +kernel
theorem U7_P : checkPairs U7u 0 0 = true := by decide +kernel

end PolygonLines.FL
