import PolygonLines.ExtDefs

/-! Kernel checks of the identities on the residue classes `2i` modulo `2520`, `11 ≤ i < 21`. -/

namespace PolygonLines.FL

theorem cls_11 : classOK 22 = true := by decide +kernel
theorem cls_12 : classOK 24 = true := by decide +kernel
theorem cls_13 : classOK 26 = true := by decide +kernel
theorem cls_14 : classOK 28 = true := by decide +kernel
theorem cls_15 : classOK 30 = true := by decide +kernel
theorem cls_16 : classOK 32 = true := by decide +kernel
theorem cls_17 : classOK 34 = true := by decide +kernel
theorem cls_18 : classOK 36 = true := by decide +kernel
theorem cls_19 : classOK 38 = true := by decide +kernel
theorem cls_20 : classOK 40 = true := by decide +kernel

theorem class_11 : ∀ i, 11 ≤ i → i < 21 → classOK (2 * i) = true := by
  intro i h1 h2
  interval_cases i
  · exact cls_11
  · exact cls_12
  · exact cls_13
  · exact cls_14
  · exact cls_15
  · exact cls_16
  · exact cls_17
  · exact cls_18
  · exact cls_19
  · exact cls_20

end PolygonLines.FL
