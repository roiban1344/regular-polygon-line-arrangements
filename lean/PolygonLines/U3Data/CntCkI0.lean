import PolygonLines.U3Data.CntDefs

/-! Kernel checks of the counting data of U3 (I, 0 to 400). -/

namespace PolygonLines.FL

theorem U3_cntI_0 : (chunk (U3u.iso.zip U3is) 0 400).all (cntIsoPass U3u (U3H)) = true := by decide +kernel

end PolygonLines.FL
