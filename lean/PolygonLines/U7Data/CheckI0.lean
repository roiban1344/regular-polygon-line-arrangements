import PolygonLines.U7Data.Data

/-! Kernel checks of the isolated points of the union of step 7, 0 to 10. -/

namespace PolygonLines.FL

theorem U7_I_0 : checkIso U7u 0 10 = true := by decide +kernel

end PolygonLines.FL
