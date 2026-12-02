import PolygonLines.U3Data.CntDefs

/-! Kernel checks of the counting data of U3 (I, 1600 to 2000). -/

namespace PolygonLines.FL

theorem U3_cntI_1600 : (chunk (U3u.iso.zip U3is) 1600 2000).all (cntIsoPass U3u (U3H)) = true := by decide +kernel

end PolygonLines.FL
