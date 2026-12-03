import PolygonLines.ExtDefs

/-! Kernel checks of the identities on the residue classes `2i` modulo `2520`, `81 ≤ i < 91`. -/

namespace PolygonLines.FL

theorem cls_81 : classOK 162 = true := by decide +kernel
theorem cls_82 : classOK 164 = true := by decide +kernel
theorem cls_83 : classOK 166 = true := by decide +kernel
theorem cls_84 : classOK 168 = true := by decide +kernel
theorem cls_85 : classOK 170 = true := by decide +kernel
theorem cls_86 : classOK 172 = true := by decide +kernel
theorem cls_87 : classOK 174 = true := by decide +kernel
theorem cls_88 : classOK 176 = true := by decide +kernel
theorem cls_89 : classOK 178 = true := by decide +kernel
theorem cls_90 : classOK 180 = true := by decide +kernel

theorem class_81 : ∀ i, 81 ≤ i → i < 91 → classOK (2 * i) = true := by
  intro i h1 h2
  interval_cases i
  · exact cls_81
  · exact cls_82
  · exact cls_83
  · exact cls_84
  · exact cls_85
  · exact cls_86
  · exact cls_87
  · exact cls_88
  · exact cls_89
  · exact cls_90

end PolygonLines.FL
