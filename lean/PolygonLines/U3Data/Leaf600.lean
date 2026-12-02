import PolygonLines.U3Data.SrcLen

/-! Kernel checks of the leaves of three lines, 600 to 675. -/

namespace PolygonLines.FL

theorem U3_LZ_600 : (chunk (S3.U3.zip (U3tgt.zip U3src)) 600 675).all (leafOK2 U3u) = true := by decide +kernel

end PolygonLines.FL
