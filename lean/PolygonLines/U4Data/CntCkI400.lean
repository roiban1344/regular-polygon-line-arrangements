import PolygonLines.U4Data.CntDefs

/-! Kernel checks of the counting data of U4 (I, 400 to 670). -/

namespace PolygonLines.FL

theorem U4_cntI_400 : (chunk (U4u.iso.zip U4is) 400 670).all (cntIsoPass U4u (hRow 7)) = true := by decide +kernel

end PolygonLines.FL
