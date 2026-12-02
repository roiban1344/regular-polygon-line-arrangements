import PolygonLines.U3Data.SrcLen

/-! Kernel checks of the leaves of three lines, 75 to 150. -/

namespace PolygonLines.FL

theorem U3_LZ_75 : (chunk (S3.U3.zip (U3tgt.zip U3src)) 75 150).all (leafOK2 U3u) = true := by decide +kernel

end PolygonLines.FL
