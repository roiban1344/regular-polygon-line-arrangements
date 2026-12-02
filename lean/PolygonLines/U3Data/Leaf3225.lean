import PolygonLines.U3Data.SrcLen

/-! Kernel checks of the leaves of three lines, 3225 to 3300. -/

namespace PolygonLines.FL

theorem U3_LZ_3225 : (chunk (S3.U3.zip (U3tgt.zip U3src)) 3225 3300).all (leafOK2 U3u) = true := by decide +kernel

end PolygonLines.FL
