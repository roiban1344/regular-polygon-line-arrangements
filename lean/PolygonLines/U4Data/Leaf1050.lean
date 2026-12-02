import PolygonLines.U4Data.Src

/-! Kernel checks of the leaves of step 4, 1050 to 1104. -/

namespace PolygonLines.FL

theorem U4_LZ_1050 : (chunk (U4leaves.zip (U4tgt.zip U4src)) 1050 1104).all (leafOK2 U4u) = true := by
  decide +kernel

end PolygonLines.FL
