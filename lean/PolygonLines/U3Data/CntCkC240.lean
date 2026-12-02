import PolygonLines.U3Data.CntDefs

/-! Kernel checks of the counting data of U3 (C, 240 to 300). -/

namespace PolygonLines.FL

theorem U3_cntC_240 : (chunk ((U3u.C.zip U3u.coef).zip U3es) 240 300).all (cntPass U3u (U3H)) = true := by decide +kernel

end PolygonLines.FL
