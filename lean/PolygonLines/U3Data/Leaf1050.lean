import PolygonLines.U3Data.SrcLen

/-! Kernel checks of the leaves of three lines, 1050 to 1125. -/

namespace PolygonLines.FL

theorem U3_LZ_1050 : (chunk (S3.U3.zip (U3tgt.zip U3src)) 1050 1125).all (leafOK2 U3u) = true := by decide +kernel

end PolygonLines.FL
