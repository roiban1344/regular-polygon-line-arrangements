import PolygonLines.U3Data.SrcLen

/-! Kernel checks of the leaves of three lines, 750 to 825. -/

namespace PolygonLines.FL

theorem U3_LZ_750 : (chunk (S3.U3.zip (U3tgt.zip U3src)) 750 825).all (leafOK2 U3u) = true := by decide +kernel

end PolygonLines.FL
