import PolygonLines.U3Data.SrcLen

/-! Kernel checks of the leaves of three lines, 150 to 225. -/

namespace PolygonLines.FL

theorem U3_LZ_150 : (chunk (S3.U3.zip (U3tgt.zip U3src)) 150 225).all (leafOK2 U3u) = true := by decide +kernel

end PolygonLines.FL
