import PolygonLines.U3Data.SrcLen

/-! Kernel checks of the leaves of three lines, 825 to 900. -/

namespace PolygonLines.FL

theorem U3_LZ_825 : (chunk (S3.U3.zip (U3tgt.zip U3src)) 825 900).all (leafOK2 U3u) = true := by decide +kernel

end PolygonLines.FL
