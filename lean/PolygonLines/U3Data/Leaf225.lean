import PolygonLines.U3Data.SrcLen

/-! Kernel checks of the leaves of three lines, 225 to 300. -/

namespace PolygonLines.FL

theorem U3_LZ_225 : (chunk (S3.U3.zip (U3tgt.zip U3src)) 225 300).all (leafOK2 U3u) = true := by decide +kernel

end PolygonLines.FL
