import PolygonLines.U3Data.SrcLen

/-! Kernel checks of the leaves of three lines, 1875 to 1950. -/

namespace PolygonLines.FL

theorem U3_LZ_1875 : (chunk (S3.U3.zip (U3tgt.zip U3src)) 1875 1950).all (leafOK2 U3u) = true := by decide +kernel

end PolygonLines.FL
