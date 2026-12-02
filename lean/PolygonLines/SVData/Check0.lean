import PolygonLines.SVData.Data
import PolygonLines.U3Data.CntData
import PolygonLines.Cover

/-! Kernel checks of the keys of the cover of three lines, 0 to 300. -/

namespace PolygonLines.FL

theorem SV_F_0 : (chunk ((covOf U3u U3es U3is).zip SVF).zipIdx 0 300).all (fOK SVG SVGT) = true := by decide +kernel

end PolygonLines.FL
