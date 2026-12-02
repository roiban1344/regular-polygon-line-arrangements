import PolygonLines.SVData.Data
import PolygonLines.U3Data.CntData
import PolygonLines.Cover

/-! Kernel checks of the keys of the cover of three lines, 900 to 1200. -/

namespace PolygonLines.FL

theorem SV_F_900 : (chunk ((covOf U3u U3es U3is).zip SVF).zipIdx 900 1200).all (fOK SVG SVGT) = true := by decide +kernel

end PolygonLines.FL
