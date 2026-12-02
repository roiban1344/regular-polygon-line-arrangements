import PolygonLines.U5Data.Src

/-! Kernel checks of the leaves of step 5, 250 to 300. -/

namespace PolygonLines.FL

theorem U5_LZ_250 : (chunk (U5leaves.zip (U5tgt.zip U5src)) 250 300).all (leafOK2 U5u) = true := by
  decide +kernel

end PolygonLines.FL
