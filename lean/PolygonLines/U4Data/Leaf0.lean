import PolygonLines.U4Data.Src

/-! Kernel checks of the leaves of step 4, 0 to 150. -/

namespace PolygonLines.FL

theorem U4_LZ_0 : (chunk (U4leaves.zip (U4tgt.zip U4src)) 0 150).all (leafOK2 U4u) = true := by
  decide +kernel

end PolygonLines.FL
