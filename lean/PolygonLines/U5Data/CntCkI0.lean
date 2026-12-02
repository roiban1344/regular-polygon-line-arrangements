import PolygonLines.U5Data.CntDefs

/-! Kernel checks of the counting data of U5 (I, 0 to 254). -/

namespace PolygonLines.FL

theorem U5_cntI_0 : (chunk (U5u.iso.zip U5is) 0 254).all (cntIsoPass U5u (hRow 9)) = true := by decide +kernel

end PolygonLines.FL
