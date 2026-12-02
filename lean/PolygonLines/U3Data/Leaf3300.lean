import PolygonLines.U3Data.SrcLen

/-! Kernel checks of the leaves of three lines, 3300 to 3353. -/

namespace PolygonLines.FL

theorem U3_LZ_3300 : (chunk (S3.U3.zip (U3tgt.zip U3src)) 3300 3353).all (leafOK2 U3u) = true := by decide +kernel

end PolygonLines.FL
