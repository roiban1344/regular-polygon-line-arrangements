import PolygonLines.U3Data.SrcLen

/-! Kernel checks of the leaves of three lines, 1425 to 1500. -/

namespace PolygonLines.FL

theorem U3_LZ_1425 : (chunk (S3.U3.zip (U3tgt.zip U3src)) 1425 1500).all (leafOK2 U3u) = true := by decide +kernel

end PolygonLines.FL
