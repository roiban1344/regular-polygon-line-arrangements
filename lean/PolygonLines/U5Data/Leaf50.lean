import PolygonLines.U5Data.Src

/-! Kernel checks of the leaves of step 5, 50 to 100. -/

namespace PolygonLines.FL

theorem U5_LZ_50 : (chunk (U5leaves.zip (U5tgt.zip U5src)) 50 100).all (leafOK2 U5u) = true := by
  decide +kernel

end PolygonLines.FL
