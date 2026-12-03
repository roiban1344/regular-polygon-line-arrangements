import PolygonLines.ExtDefs

/-! Kernel checks of the identities on the residue classes `2i` modulo `2520`, `41 ≤ i < 51`. -/

namespace PolygonLines.FL

theorem cls_41 : classOK 82 = true := by decide +kernel
theorem cls_42 : classOK 84 = true := by decide +kernel
theorem cls_43 : classOK 86 = true := by decide +kernel
theorem cls_44 : classOK 88 = true := by decide +kernel
theorem cls_45 : classOK 90 = true := by decide +kernel
theorem cls_46 : classOK 92 = true := by decide +kernel
theorem cls_47 : classOK 94 = true := by decide +kernel
theorem cls_48 : classOK 96 = true := by decide +kernel
theorem cls_49 : classOK 98 = true := by decide +kernel
theorem cls_50 : classOK 100 = true := by decide +kernel

theorem class_41 : ∀ i, 41 ≤ i → i < 51 → classOK (2 * i) = true := by
  intro i h1 h2
  interval_cases i
  · exact cls_41
  · exact cls_42
  · exact cls_43
  · exact cls_44
  · exact cls_45
  · exact cls_46
  · exact cls_47
  · exact cls_48
  · exact cls_49
  · exact cls_50

end PolygonLines.FL
