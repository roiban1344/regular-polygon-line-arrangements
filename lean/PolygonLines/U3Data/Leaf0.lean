import PolygonLines.U3Data.SrcLen

/-! Kernel checks of the leaves of three lines, 0 to 75. -/

namespace PolygonLines.FL

theorem U3_LZ_0 : (chunk (S3.U3.zip (U3tgt.zip U3src)) 0 75).all (leafOK2 U3u) = true := by decide +kernel

end PolygonLines.FL
