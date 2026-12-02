import PolygonLines.U5Data.Src

/-! Kernel checks of the leaves of step 5, 200 to 250. -/

namespace PolygonLines.FL

theorem U5_LZ_200 : (chunk (U5leaves.zip (U5tgt.zip U5src)) 200 250).all (leafOK2 U5u) = true := by
  decide +kernel

end PolygonLines.FL
