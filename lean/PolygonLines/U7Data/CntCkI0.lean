import PolygonLines.U7Data.CntDefs

/-! Kernel checks of the counting data of U7 (I, 0 to 10). -/

namespace PolygonLines.FL

theorem U7_cntI_0 : (chunk (U7u.iso.zip U7is) 0 10).all (cntIsoPass U7u (hRow 13)) = true := by decide +kernel

end PolygonLines.FL
