import PolygonLines.U3Data.SrcLen

/-! Kernel checks of the leaves of three lines, 1275 to 1350. -/

namespace PolygonLines.FL

theorem U3_LZ_1275 : (chunk (S3.U3.zip (U3tgt.zip U3src)) 1275 1350).all (leafOK2 U3u) = true := by decide +kernel

end PolygonLines.FL
