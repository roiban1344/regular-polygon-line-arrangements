import PolygonLines.U3Data.SrcLen

/-! Kernel checks of the leaves of three lines, 675 to 750. -/

namespace PolygonLines.FL

theorem U3_LZ_675 : (chunk (S3.U3.zip (U3tgt.zip U3src)) 675 750).all (leafOK2 U3u) = true := by decide +kernel

end PolygonLines.FL
