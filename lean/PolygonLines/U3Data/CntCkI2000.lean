import PolygonLines.U3Data.CntDefs

/-! Kernel checks of the counting data of U3 (I, 2000 to 2148). -/

namespace PolygonLines.FL

theorem U3_cntI_2000 : (chunk (U3u.iso.zip U3is) 2000 2148).all (cntIsoPass U3u (U3H)) = true := by decide +kernel

end PolygonLines.FL
