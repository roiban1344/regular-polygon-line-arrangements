import PolygonLines.U3Data.SrcLen

/-! Kernel checks of the leaves of three lines, 2925 to 3000. -/

namespace PolygonLines.FL

theorem U3_LZ_2925 : (chunk (S3.U3.zip (U3tgt.zip U3src)) 2925 3000).all (leafOK2 U3u) = true := by decide +kernel

end PolygonLines.FL
