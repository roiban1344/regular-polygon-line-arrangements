import PolygonLines.U3Data.SrcLen

/-! Kernel checks of the leaves of three lines, 2175 to 2250. -/

namespace PolygonLines.FL

theorem U3_LZ_2175 : (chunk (S3.U3.zip (U3tgt.zip U3src)) 2175 2250).all (leafOK2 U3u) = true := by decide +kernel

end PolygonLines.FL
