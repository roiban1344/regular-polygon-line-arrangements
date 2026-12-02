import PolygonLines.U3Data.SrcLen

/-! Kernel checks of the leaves of three lines, 1800 to 1875. -/

namespace PolygonLines.FL

theorem U3_LZ_1800 : (chunk (S3.U3.zip (U3tgt.zip U3src)) 1800 1875).all (leafOK2 U3u) = true := by decide +kernel

end PolygonLines.FL
