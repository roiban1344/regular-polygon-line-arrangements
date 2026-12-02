import PolygonLines.U3Data.Src

/-! The lengths of the leaf lists of three lines. -/

namespace PolygonLines.FL

theorem U3_lens' : S3.U3.length = U3tgt.length ∧ S3.U3.length = U3src.length := by decide +kernel

end PolygonLines.FL
