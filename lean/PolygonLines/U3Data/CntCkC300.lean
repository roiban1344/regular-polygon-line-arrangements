import PolygonLines.U3Data.CntDefs

/-! Kernel checks of the counting data of U3 (C, 300 to 360). -/

namespace PolygonLines.FL

theorem U3_cntC_300 : (chunk ((U3u.C.zip U3u.coef).zip U3es) 300 360).all (cntPass U3u (U3H)) = true := by decide +kernel

end PolygonLines.FL
