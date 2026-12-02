import PolygonLines.U3Data.SrcLen

/-! Kernel checks of the leaves of three lines, 2400 to 2475. -/

namespace PolygonLines.FL

theorem U3_LZ_2400 : (chunk (S3.U3.zip (U3tgt.zip U3src)) 2400 2475).all (leafOK2 U3u) = true := by decide +kernel

end PolygonLines.FL
