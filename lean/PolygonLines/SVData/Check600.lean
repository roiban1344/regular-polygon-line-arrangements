import PolygonLines.SVData.Data
import PolygonLines.U3Data.CntData
import PolygonLines.Cover

/-! Kernel checks of the keys of the cover of three lines, 600 to 900. -/

namespace PolygonLines.FL

theorem SV_F_600 : (chunk ((covOf U3u U3es U3is).zip SVF).zipIdx 600 900).all (fOK SVG SVGT) = true := by decide +kernel

end PolygonLines.FL
