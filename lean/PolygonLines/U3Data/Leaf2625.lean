import PolygonLines.U3Data.SrcLen

/-! Kernel checks of the leaves of three lines, 2625 to 2700. -/

namespace PolygonLines.FL

theorem U3_LZ_2625 : (chunk (S3.U3.zip (U3tgt.zip U3src)) 2625 2700).all (leafOK2 U3u) = true := by decide +kernel

end PolygonLines.FL
