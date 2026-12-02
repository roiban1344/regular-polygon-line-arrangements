import PolygonLines.U5Data.CntDefs

/-! Kernel checks of the counting data of U5 (C, 0 to 10). -/

namespace PolygonLines.FL

theorem U5_cntC_0 : (chunk ((U5u.C.zip U5u.coef).zip U5es) 0 10).all (cntPass U5u (hRow 9)) = true := by decide +kernel

end PolygonLines.FL
