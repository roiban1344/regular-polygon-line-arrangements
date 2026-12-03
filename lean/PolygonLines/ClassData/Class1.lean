import PolygonLines.ExtDefs

/-! Kernel checks of the identities on the residue classes `2i` modulo `2520`, `1 ≤ i < 11`. -/

namespace PolygonLines.FL

theorem cls_1 : classOK 2 = true := by decide +kernel
theorem cls_2 : classOK 4 = true := by decide +kernel
theorem cls_3 : classOK 6 = true := by decide +kernel
theorem cls_4 : classOK 8 = true := by decide +kernel
theorem cls_5 : classOK 10 = true := by decide +kernel
theorem cls_6 : classOK 12 = true := by decide +kernel
theorem cls_7 : classOK 14 = true := by decide +kernel
theorem cls_8 : classOK 16 = true := by decide +kernel
theorem cls_9 : classOK 18 = true := by decide +kernel
theorem cls_10 : classOK 20 = true := by decide +kernel

theorem class_1 : ∀ i, 1 ≤ i → i < 11 → classOK (2 * i) = true := by
  intro i h1 h2
  interval_cases i
  · exact cls_1
  · exact cls_2
  · exact cls_3
  · exact cls_4
  · exact cls_5
  · exact cls_6
  · exact cls_7
  · exact cls_8
  · exact cls_9
  · exact cls_10

end PolygonLines.FL
