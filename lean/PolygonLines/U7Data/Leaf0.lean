import PolygonLines.U7Data.Src

/-! Kernel checks of the leaves of step 7, 0 to 10. -/

namespace PolygonLines.FL

theorem U7_LZ_0 : (chunk (U7leaves.zip (U7tgt.zip U7src)) 0 10).all (leafOK2 U7u) = true := by
  decide +kernel

end PolygonLines.FL
