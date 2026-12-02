import PolygonLines.U3Data.SrcLen

/-! Kernel checks of the leaves of three lines, 2250 to 2325. -/

namespace PolygonLines.FL

theorem U3_LZ_2250 : (chunk (S3.U3.zip (U3tgt.zip U3src)) 2250 2325).all (leafOK2 U3u) = true := by decide +kernel

end PolygonLines.FL
