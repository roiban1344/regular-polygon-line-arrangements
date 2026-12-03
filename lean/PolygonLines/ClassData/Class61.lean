import PolygonLines.ExtDefs

/-! Kernel checks of the identities on the residue classes `2i` modulo `2520`, `61 ≤ i < 71`. -/

namespace PolygonLines.FL

theorem cls_61 : classOK 122 = true := by decide +kernel
theorem cls_62 : classOK 124 = true := by decide +kernel
theorem cls_63 : classOK 126 = true := by decide +kernel
theorem cls_64 : classOK 128 = true := by decide +kernel
theorem cls_65 : classOK 130 = true := by decide +kernel
theorem cls_66 : classOK 132 = true := by decide +kernel
theorem cls_67 : classOK 134 = true := by decide +kernel
theorem cls_68 : classOK 136 = true := by decide +kernel
theorem cls_69 : classOK 138 = true := by decide +kernel
theorem cls_70 : classOK 140 = true := by decide +kernel

theorem class_61 : ∀ i, 61 ≤ i → i < 71 → classOK (2 * i) = true := by
  intro i h1 h2
  interval_cases i
  · exact cls_61
  · exact cls_62
  · exact cls_63
  · exact cls_64
  · exact cls_65
  · exact cls_66
  · exact cls_67
  · exact cls_68
  · exact cls_69
  · exact cls_70

end PolygonLines.FL
