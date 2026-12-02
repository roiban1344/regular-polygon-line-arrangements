import PolygonLines.U3Data.SrcLen

/-! Kernel checks of the leaves of three lines, 3000 to 3075. -/

namespace PolygonLines.FL

theorem U3_LZ_3000 : (chunk (S3.U3.zip (U3tgt.zip U3src)) 3000 3075).all (leafOK2 U3u) = true := by decide +kernel

end PolygonLines.FL
