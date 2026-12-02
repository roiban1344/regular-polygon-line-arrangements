import PolygonLines.U3Data.SrcLen

/-! Kernel checks of the leaves of three lines, 975 to 1050. -/

namespace PolygonLines.FL

theorem U3_LZ_975 : (chunk (S3.U3.zip (U3tgt.zip U3src)) 975 1050).all (leafOK2 U3u) = true := by decide +kernel

end PolygonLines.FL
