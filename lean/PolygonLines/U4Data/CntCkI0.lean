import PolygonLines.U4Data.CntDefs

/-! Kernel checks of the counting data of U4 (I, 0 to 400). -/

namespace PolygonLines.FL

theorem U4_cntI_0 : (chunk (U4u.iso.zip U4is) 0 400).all (cntIsoPass U4u (hRow 7)) = true := by decide +kernel

end PolygonLines.FL
