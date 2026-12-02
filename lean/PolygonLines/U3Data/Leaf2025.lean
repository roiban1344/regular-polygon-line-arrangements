import PolygonLines.U3Data.SrcLen

/-! Kernel checks of the leaves of three lines, 2025 to 2100. -/

namespace PolygonLines.FL

theorem U3_LZ_2025 : (chunk (S3.U3.zip (U3tgt.zip U3src)) 2025 2100).all (leafOK2 U3u) = true := by decide +kernel

end PolygonLines.FL
