import PolygonLines.U3Data.SrcLen

/-! Kernel checks of the leaves of three lines, 2775 to 2850. -/

namespace PolygonLines.FL

theorem U3_LZ_2775 : (chunk (S3.U3.zip (U3tgt.zip U3src)) 2775 2850).all (leafOK2 U3u) = true := by decide +kernel

end PolygonLines.FL
