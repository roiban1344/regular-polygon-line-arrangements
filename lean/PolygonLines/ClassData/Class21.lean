import PolygonLines.ExtDefs

/-! Kernel checks of the identities on the residue classes `2i` modulo `2520`, `21 ≤ i < 31`. -/

namespace PolygonLines.FL

theorem cls_21 : classOK 42 = true := by decide +kernel
theorem cls_22 : classOK 44 = true := by decide +kernel
theorem cls_23 : classOK 46 = true := by decide +kernel
theorem cls_24 : classOK 48 = true := by decide +kernel
theorem cls_25 : classOK 50 = true := by decide +kernel
theorem cls_26 : classOK 52 = true := by decide +kernel
theorem cls_27 : classOK 54 = true := by decide +kernel
theorem cls_28 : classOK 56 = true := by decide +kernel
theorem cls_29 : classOK 58 = true := by decide +kernel
theorem cls_30 : classOK 60 = true := by decide +kernel

theorem class_21 : ∀ i, 21 ≤ i → i < 31 → classOK (2 * i) = true := by
  intro i h1 h2
  interval_cases i
  · exact cls_21
  · exact cls_22
  · exact cls_23
  · exact cls_24
  · exact cls_25
  · exact cls_26
  · exact cls_27
  · exact cls_28
  · exact cls_29
  · exact cls_30

end PolygonLines.FL
