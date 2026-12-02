import PolygonLines.U4Data.Src

/-! Kernel checks of the leaves of step 4, 300 to 450. -/

namespace PolygonLines.FL

theorem U4_LZ_300 : (chunk (U4leaves.zip (U4tgt.zip U4src)) 300 450).all (leafOK2 U4u) = true := by
  decide +kernel

end PolygonLines.FL
