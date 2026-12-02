import PolygonLines.U3Data.SrcLen

/-! Kernel checks of the leaves of three lines, 2475 to 2550. -/

namespace PolygonLines.FL

theorem U3_LZ_2475 : (chunk (S3.U3.zip (U3tgt.zip U3src)) 2475 2550).all (leafOK2 U3u) = true := by decide +kernel

end PolygonLines.FL
