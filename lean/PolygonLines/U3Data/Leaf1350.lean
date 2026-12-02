import PolygonLines.U3Data.SrcLen

/-! Kernel checks of the leaves of three lines, 1350 to 1425. -/

namespace PolygonLines.FL

theorem U3_LZ_1350 : (chunk (S3.U3.zip (U3tgt.zip U3src)) 1350 1425).all (leafOK2 U3u) = true := by decide +kernel

end PolygonLines.FL
