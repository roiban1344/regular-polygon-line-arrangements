import PolygonLines.U6Data.CntDefs

/-! Kernel checks of the counting data of U6 (I, 0 to 70). -/

namespace PolygonLines.FL

theorem U6_cntI_0 : (chunk (U6u.iso.zip U6is) 0 70).all (cntIsoPass U6u (hRow 11)) = true := by decide +kernel

end PolygonLines.FL
