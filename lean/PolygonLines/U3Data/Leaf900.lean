import PolygonLines.U3Data.SrcLen

/-! Kernel checks of the leaves of three lines, 900 to 975. -/

namespace PolygonLines.FL

theorem U3_LZ_900 : (chunk (S3.U3.zip (U3tgt.zip U3src)) 900 975).all (leafOK2 U3u) = true := by decide +kernel

end PolygonLines.FL
