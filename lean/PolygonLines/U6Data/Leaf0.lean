import PolygonLines.U6Data.Src

/-! Kernel checks of the leaves of step 6, 0 to 50. -/

namespace PolygonLines.FL

theorem U6_LZ_0 : (chunk (U6leaves.zip (U6tgt.zip U6src)) 0 50).all (leafOK2 U6u) = true := by
  decide +kernel

end PolygonLines.FL
