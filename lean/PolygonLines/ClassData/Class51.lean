import PolygonLines.ExtDefs

/-! Kernel checks of the identities on the residue classes `2i` modulo `2520`, `51 ≤ i < 61`. -/

namespace PolygonLines.FL

theorem cls_51 : classOK 102 = true := by decide +kernel
theorem cls_52 : classOK 104 = true := by decide +kernel
theorem cls_53 : classOK 106 = true := by decide +kernel
theorem cls_54 : classOK 108 = true := by decide +kernel
theorem cls_55 : classOK 110 = true := by decide +kernel
theorem cls_56 : classOK 112 = true := by decide +kernel
theorem cls_57 : classOK 114 = true := by decide +kernel
theorem cls_58 : classOK 116 = true := by decide +kernel
theorem cls_59 : classOK 118 = true := by decide +kernel
theorem cls_60 : classOK 120 = true := by decide +kernel

theorem class_51 : ∀ i, 51 ≤ i → i < 61 → classOK (2 * i) = true := by
  intro i h1 h2
  interval_cases i
  · exact cls_51
  · exact cls_52
  · exact cls_53
  · exact cls_54
  · exact cls_55
  · exact cls_56
  · exact cls_57
  · exact cls_58
  · exact cls_59
  · exact cls_60

end PolygonLines.FL
