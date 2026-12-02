import PolygonLines.U3Data.CntDefs

/-! Kernel checks of the counting data of U3 (C, 120 to 180). -/

namespace PolygonLines.FL

theorem U3_cntC_120 : (chunk ((U3u.C.zip U3u.coef).zip U3es) 120 180).all (cntPass U3u (U3H)) = true := by decide +kernel

end PolygonLines.FL
