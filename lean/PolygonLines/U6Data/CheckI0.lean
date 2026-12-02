import PolygonLines.U6Data.Data

/-! Kernel checks of the isolated points of the union of step 6, 0 to 70. -/

namespace PolygonLines.FL

theorem U6_I_0 : checkIso U6u 0 70 = true := by decide +kernel

end PolygonLines.FL
