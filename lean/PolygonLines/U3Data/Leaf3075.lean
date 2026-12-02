import PolygonLines.U3Data.SrcLen

/-! Kernel checks of the leaves of three lines, 3075 to 3150. -/

namespace PolygonLines.FL

theorem U3_LZ_3075 : (chunk (S3.U3.zip (U3tgt.zip U3src)) 3075 3150).all (leafOK2 U3u) = true := by decide +kernel

end PolygonLines.FL
