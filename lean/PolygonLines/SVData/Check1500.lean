import PolygonLines.SVData.Data
import PolygonLines.U3Data.CntData
import PolygonLines.Cover

/-! Kernel checks of the keys of the cover of three lines, 1500 to 1800. -/

namespace PolygonLines.FL

theorem SV_F_1500 : (chunk ((covOf U3u U3es U3is).zip SVF).zipIdx 1500 1800).all (fOK SVG SVGT) = true := by decide +kernel

end PolygonLines.FL
