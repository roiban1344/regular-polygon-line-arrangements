import PolygonLines.U4Data.CntDefs

/-! Kernel checks of the counting data of U4 (C, 60 to 78). -/

namespace PolygonLines.FL

theorem U4_cntC_60 : (chunk ((U4u.C.zip U4u.coef).zip U4es) 60 78).all (cntPass U4u (hRow 7)) = true := by decide +kernel

end PolygonLines.FL
