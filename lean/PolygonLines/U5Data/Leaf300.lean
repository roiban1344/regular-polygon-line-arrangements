import PolygonLines.U5Data.Src

/-! Kernel checks of the leaves of step 5, 300 to 332. -/

namespace PolygonLines.FL

theorem U5_LZ_300 : (chunk (U5leaves.zip (U5tgt.zip U5src)) 300 332).all (leafOK2 U5u) = true := by
  decide +kernel

end PolygonLines.FL
