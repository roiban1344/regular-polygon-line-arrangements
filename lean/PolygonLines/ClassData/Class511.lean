import PolygonLines.ExtDefs

/-! Kernel checks of the identities on the residue classes `2i` modulo `2520`, `511 ≤ i < 521`. -/

namespace PolygonLines.FL

theorem cls_511 : classOK 1022 = true := by decide +kernel
theorem cls_512 : classOK 1024 = true := by decide +kernel
theorem cls_513 : classOK 1026 = true := by decide +kernel
theorem cls_514 : classOK 1028 = true := by decide +kernel
theorem cls_515 : classOK 1030 = true := by decide +kernel
theorem cls_516 : classOK 1032 = true := by decide +kernel
theorem cls_517 : classOK 1034 = true := by decide +kernel
theorem cls_518 : classOK 1036 = true := by decide +kernel
theorem cls_519 : classOK 1038 = true := by decide +kernel
theorem cls_520 : classOK 1040 = true := by decide +kernel

theorem class_511 : ∀ i, 511 ≤ i → i < 521 → classOK (2 * i) = true := by
  intro i h1 h2
  interval_cases i
  · exact cls_511
  · exact cls_512
  · exact cls_513
  · exact cls_514
  · exact cls_515
  · exact cls_516
  · exact cls_517
  · exact cls_518
  · exact cls_519
  · exact cls_520

end PolygonLines.FL
