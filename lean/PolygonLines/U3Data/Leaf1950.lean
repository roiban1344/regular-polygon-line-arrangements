import PolygonLines.U3Data.SrcLen

/-! Kernel checks of the leaves of three lines, 1950 to 2025. -/

namespace PolygonLines.FL

theorem U3_LZ_1950 : (chunk (S3.U3.zip (U3tgt.zip U3src)) 1950 2025).all (leafOK2 U3u) = true := by decide +kernel

end PolygonLines.FL
