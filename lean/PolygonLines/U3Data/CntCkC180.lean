import PolygonLines.U3Data.CntDefs

/-! Kernel checks of the counting data of U3 (C, 180 to 240). -/

namespace PolygonLines.FL

theorem U3_cntC_180 : (chunk ((U3u.C.zip U3u.coef).zip U3es) 180 240).all (cntPass U3u (U3H)) = true := by decide +kernel

end PolygonLines.FL
