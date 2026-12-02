import PolygonLines.U4Data.Src

/-! Kernel checks of the leaves of step 4, 900 to 1050. -/

namespace PolygonLines.FL

theorem U4_LZ_900 : (chunk (U4leaves.zip (U4tgt.zip U4src)) 900 1050).all (leafOK2 U4u) = true := by
  decide +kernel

end PolygonLines.FL
