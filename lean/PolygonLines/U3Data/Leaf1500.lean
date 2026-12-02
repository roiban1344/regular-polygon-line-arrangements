import PolygonLines.U3Data.SrcLen

/-! Kernel checks of the leaves of three lines, 1500 to 1575. -/

namespace PolygonLines.FL

theorem U3_LZ_1500 : (chunk (S3.U3.zip (U3tgt.zip U3src)) 1500 1575).all (leafOK2 U3u) = true := by decide +kernel

end PolygonLines.FL
