import PolygonLines.U3Data.SrcLen

/-! Kernel checks of the leaves of three lines, 2850 to 2925. -/

namespace PolygonLines.FL

theorem U3_LZ_2850 : (chunk (S3.U3.zip (U3tgt.zip U3src)) 2850 2925).all (leafOK2 U3u) = true := by decide +kernel

end PolygonLines.FL
