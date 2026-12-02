import PolygonLines.U3Data.CntDefs

/-! Kernel checks of the counting data of U3 (I, 400 to 800). -/

namespace PolygonLines.FL

theorem U3_cntI_400 : (chunk (U3u.iso.zip U3is) 400 800).all (cntIsoPass U3u (U3H)) = true := by decide +kernel

end PolygonLines.FL
