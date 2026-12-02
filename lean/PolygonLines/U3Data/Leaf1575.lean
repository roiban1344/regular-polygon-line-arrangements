import PolygonLines.U3Data.SrcLen

/-! Kernel checks of the leaves of three lines, 1575 to 1650. -/

namespace PolygonLines.FL

theorem U3_LZ_1575 : (chunk (S3.U3.zip (U3tgt.zip U3src)) 1575 1650).all (leafOK2 U3u) = true := by decide +kernel

end PolygonLines.FL
