import PolygonLines.U4Data.Data

/-! Kernel checks of the isolated points of the union of step 4, 600 to 670. -/

namespace PolygonLines.FL

theorem U4_I_600 : checkIso U4u 600 670 = true := by decide +kernel

end PolygonLines.FL
