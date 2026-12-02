import PolygonLines.U4Data.Data

/-! Kernel checks of the isolated points of the union of step 4, 300 to 600. -/

namespace PolygonLines.FL

theorem U4_I_300 : checkIso U4u 300 600 = true := by decide +kernel

end PolygonLines.FL
