import PolygonLines.U4Data.Data

/-! Kernel checks of the isolated points of the union of step 4, 0 to 300. -/

namespace PolygonLines.FL

theorem U4_I_0 : checkIso U4u 0 300 = true := by decide +kernel

end PolygonLines.FL
