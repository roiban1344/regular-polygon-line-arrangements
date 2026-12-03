import PolygonLines.ExtDefs

/-! Kernel checks of the identities on the residue classes `2i` modulo `2520`, `31 ≤ i < 41`. -/

namespace PolygonLines.FL

theorem cls_31 : classOK 62 = true := by decide +kernel
theorem cls_32 : classOK 64 = true := by decide +kernel
theorem cls_33 : classOK 66 = true := by decide +kernel
theorem cls_34 : classOK 68 = true := by decide +kernel
theorem cls_35 : classOK 70 = true := by decide +kernel
theorem cls_36 : classOK 72 = true := by decide +kernel
theorem cls_37 : classOK 74 = true := by decide +kernel
theorem cls_38 : classOK 76 = true := by decide +kernel
theorem cls_39 : classOK 78 = true := by decide +kernel
theorem cls_40 : classOK 80 = true := by decide +kernel

theorem class_31 : ∀ i, 31 ≤ i → i < 41 → classOK (2 * i) = true := by
  intro i h1 h2
  interval_cases i
  · exact cls_31
  · exact cls_32
  · exact cls_33
  · exact cls_34
  · exact cls_35
  · exact cls_36
  · exact cls_37
  · exact cls_38
  · exact cls_39
  · exact cls_40

end PolygonLines.FL
