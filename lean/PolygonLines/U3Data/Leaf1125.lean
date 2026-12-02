import PolygonLines.U3Data.SrcLen

/-! Kernel checks of the leaves of three lines, 1125 to 1200. -/

namespace PolygonLines.FL

theorem U3_LZ_1125 : (chunk (S3.U3.zip (U3tgt.zip U3src)) 1125 1200).all (leafOK2 U3u) = true := by decide +kernel

end PolygonLines.FL
