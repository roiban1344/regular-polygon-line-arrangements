import PolygonLines.U6Data.Src

/-! Kernel checks of the leaves of step 6, 50 to 70. -/

namespace PolygonLines.FL

theorem U6_LZ_50 : (chunk (U6leaves.zip (U6tgt.zip U6src)) 50 70).all (leafOK2 U6u) = true := by
  decide +kernel

end PolygonLines.FL
