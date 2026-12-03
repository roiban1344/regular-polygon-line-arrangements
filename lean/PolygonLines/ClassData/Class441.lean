import PolygonLines.ExtDefs

/-! Kernel checks of the identities on the residue classes `2i` modulo `2520`, `441 ≤ i < 451`. -/

namespace PolygonLines.FL

theorem cls_441 : classOK 882 = true := by decide +kernel
theorem cls_442 : classOK 884 = true := by decide +kernel
theorem cls_443 : classOK 886 = true := by decide +kernel
theorem cls_444 : classOK 888 = true := by decide +kernel
theorem cls_445 : classOK 890 = true := by decide +kernel
theorem cls_446 : classOK 892 = true := by decide +kernel
theorem cls_447 : classOK 894 = true := by decide +kernel
theorem cls_448 : classOK 896 = true := by decide +kernel
theorem cls_449 : classOK 898 = true := by decide +kernel
theorem cls_450 : classOK 900 = true := by decide +kernel

theorem class_441 : ∀ i, 441 ≤ i → i < 451 → classOK (2 * i) = true := by
  intro i h1 h2
  interval_cases i
  · exact cls_441
  · exact cls_442
  · exact cls_443
  · exact cls_444
  · exact cls_445
  · exact cls_446
  · exact cls_447
  · exact cls_448
  · exact cls_449
  · exact cls_450

end PolygonLines.FL
