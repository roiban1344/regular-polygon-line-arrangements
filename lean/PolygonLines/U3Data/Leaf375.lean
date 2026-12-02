import PolygonLines.U3Data.SrcLen

/-! Kernel checks of the leaves of three lines, 375 to 450. -/

namespace PolygonLines.FL

theorem U3_LZ_375 : (chunk (S3.U3.zip (U3tgt.zip U3src)) 375 450).all (leafOK2 U3u) = true := by decide +kernel

end PolygonLines.FL
