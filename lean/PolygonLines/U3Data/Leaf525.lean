import PolygonLines.U3Data.SrcLen

/-! Kernel checks of the leaves of three lines, 525 to 600. -/

namespace PolygonLines.FL

theorem U3_LZ_525 : (chunk (S3.U3.zip (U3tgt.zip U3src)) 525 600).all (leafOK2 U3u) = true := by decide +kernel

end PolygonLines.FL
