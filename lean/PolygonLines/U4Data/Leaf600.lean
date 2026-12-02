import PolygonLines.U4Data.Src

/-! Kernel checks of the leaves of step 4, 600 to 750. -/

namespace PolygonLines.FL

theorem U4_LZ_600 : (chunk (U4leaves.zip (U4tgt.zip U4src)) 600 750).all (leafOK2 U4u) = true := by
  decide +kernel

end PolygonLines.FL
