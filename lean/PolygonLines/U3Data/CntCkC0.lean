import PolygonLines.U3Data.CntDefs

/-! Kernel checks of the counting data of U3 (C, 0 to 60). -/

namespace PolygonLines.FL

theorem U3_cntC_0 : (chunk ((U3u.C.zip U3u.coef).zip U3es) 0 60).all (cntPass U3u (U3H)) = true := by decide +kernel

end PolygonLines.FL
