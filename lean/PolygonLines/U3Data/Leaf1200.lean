import PolygonLines.U3Data.SrcLen

/-! Kernel checks of the leaves of three lines, 1200 to 1275. -/

namespace PolygonLines.FL

theorem U3_LZ_1200 : (chunk (S3.U3.zip (U3tgt.zip U3src)) 1200 1275).all (leafOK2 U3u) = true := by decide +kernel

end PolygonLines.FL
