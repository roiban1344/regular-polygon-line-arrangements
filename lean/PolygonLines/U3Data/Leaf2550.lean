import PolygonLines.U3Data.SrcLen

/-! Kernel checks of the leaves of three lines, 2550 to 2625. -/

namespace PolygonLines.FL

theorem U3_LZ_2550 : (chunk (S3.U3.zip (U3tgt.zip U3src)) 2550 2625).all (leafOK2 U3u) = true := by decide +kernel

end PolygonLines.FL
