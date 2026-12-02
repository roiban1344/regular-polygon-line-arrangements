import PolygonLines.U3Data.SrcLen

/-! Kernel checks of the leaves of three lines, 2325 to 2400. -/

namespace PolygonLines.FL

theorem U3_LZ_2325 : (chunk (S3.U3.zip (U3tgt.zip U3src)) 2325 2400).all (leafOK2 U3u) = true := by decide +kernel

end PolygonLines.FL
