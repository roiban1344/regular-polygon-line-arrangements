import PolygonLines.U5Data.Src

/-! Kernel checks of the leaves of step 5, 0 to 50. -/

namespace PolygonLines.FL

theorem U5_LZ_0 : (chunk (U5leaves.zip (U5tgt.zip U5src)) 0 50).all (leafOK2 U5u) = true := by
  decide +kernel

end PolygonLines.FL
