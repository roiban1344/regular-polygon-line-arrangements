import PolygonLines.U3Data.SrcLen

/-! Kernel checks of the leaves of three lines, 2100 to 2175. -/

namespace PolygonLines.FL

theorem U3_LZ_2100 : (chunk (S3.U3.zip (U3tgt.zip U3src)) 2100 2175).all (leafOK2 U3u) = true := by decide +kernel

end PolygonLines.FL
