import PolygonLines.U3Data.SrcLen

/-! Kernel checks of the leaves of three lines, 1725 to 1800. -/

namespace PolygonLines.FL

theorem U3_LZ_1725 : (chunk (S3.U3.zip (U3tgt.zip U3src)) 1725 1800).all (leafOK2 U3u) = true := by decide +kernel

end PolygonLines.FL
