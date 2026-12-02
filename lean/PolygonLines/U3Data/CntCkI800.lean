import PolygonLines.U3Data.CntDefs

/-! Kernel checks of the counting data of U3 (I, 800 to 1200). -/

namespace PolygonLines.FL

theorem U3_cntI_800 : (chunk (U3u.iso.zip U3is) 800 1200).all (cntIsoPass U3u (U3H)) = true := by decide +kernel

end PolygonLines.FL
