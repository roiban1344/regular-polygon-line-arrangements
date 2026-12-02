import PolygonLines.U4Data.Src

/-! Kernel checks of the leaves of step 4, 750 to 900. -/

namespace PolygonLines.FL

theorem U4_LZ_750 : (chunk (U4leaves.zip (U4tgt.zip U4src)) 750 900).all (leafOK2 U4u) = true := by
  decide +kernel

end PolygonLines.FL
