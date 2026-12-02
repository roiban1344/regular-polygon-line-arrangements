import PolygonLines.U5Data.Data

/-! Kernel checks of the isolated points of the union of step 5, 0 to 254. -/

namespace PolygonLines.FL

theorem U5_I_0 : checkIso U5u 0 254 = true := by decide +kernel

end PolygonLines.FL
