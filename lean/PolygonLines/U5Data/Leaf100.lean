import PolygonLines.U5Data.Src

/-! Kernel checks of the leaves of step 5, 100 to 150. -/

namespace PolygonLines.FL

theorem U5_LZ_100 : (chunk (U5leaves.zip (U5tgt.zip U5src)) 100 150).all (leafOK2 U5u) = true := by
  decide +kernel

end PolygonLines.FL
