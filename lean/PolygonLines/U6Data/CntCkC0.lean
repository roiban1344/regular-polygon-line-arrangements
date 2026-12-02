import PolygonLines.U6Data.CntDefs

/-! Kernel checks of the counting data of U6 (C, 0 to 0). -/

namespace PolygonLines.FL

theorem U6_cntC_0 : (chunk ((U6u.C.zip U6u.coef).zip U6es) 0 0).all (cntPass U6u (hRow 11)) = true := by decide +kernel

end PolygonLines.FL
