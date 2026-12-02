import PolygonLines.U4Data.Src

/-! Kernel checks of the leaves of step 4, 450 to 600. -/

namespace PolygonLines.FL

theorem U4_LZ_450 : (chunk (U4leaves.zip (U4tgt.zip U4src)) 450 600).all (leafOK2 U4u) = true := by
  decide +kernel

end PolygonLines.FL
