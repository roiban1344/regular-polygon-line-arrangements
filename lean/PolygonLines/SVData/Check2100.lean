import PolygonLines.SVData.Data
import PolygonLines.U3Data.CntData
import PolygonLines.Cover

/-! Kernel checks of the keys of the cover of three lines, 2100 to 2400. -/

namespace PolygonLines.FL

theorem SV_F_2100 : (chunk ((covOf U3u U3es U3is).zip SVF).zipIdx 2100 2400).all (fOK SVG SVGT) = true := by decide +kernel

end PolygonLines.FL
