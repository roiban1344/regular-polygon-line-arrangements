import PolygonLines.U7Data.CntDefs

/-! Kernel checks of the counting data of U7 (C, 0 to 0). -/

namespace PolygonLines.FL

theorem U7_cntC_0 : (chunk ((U7u.C.zip U7u.coef).zip U7es) 0 0).all (cntPass U7u (hRow 13)) = true := by decide +kernel

end PolygonLines.FL
