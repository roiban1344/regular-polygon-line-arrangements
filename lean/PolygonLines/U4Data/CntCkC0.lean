import PolygonLines.U4Data.CntDefs

/-! Kernel checks of the counting data of U4 (C, 0 to 60). -/

namespace PolygonLines.FL

theorem U4_cntC_0 : (chunk ((U4u.C.zip U4u.coef).zip U4es) 0 60).all (cntPass U4u (hRow 7)) = true := by decide +kernel

end PolygonLines.FL
