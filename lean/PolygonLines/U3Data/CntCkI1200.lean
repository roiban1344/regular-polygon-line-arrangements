import PolygonLines.U3Data.CntDefs

/-! Kernel checks of the counting data of U3 (I, 1200 to 1600). -/

namespace PolygonLines.FL

theorem U3_cntI_1200 : (chunk (U3u.iso.zip U3is) 1200 1600).all (cntIsoPass U3u (U3H)) = true := by decide +kernel

end PolygonLines.FL
