import PolygonLines.U4Data.Src

/-! Kernel checks of the leaves of step 4, 150 to 300. -/

namespace PolygonLines.FL

theorem U4_LZ_150 : (chunk (U4leaves.zip (U4tgt.zip U4src)) 150 300).all (leafOK2 U4u) = true := by
  decide +kernel

end PolygonLines.FL
