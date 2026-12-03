import PolygonLines.ExtDefs

/-! Kernel checks of the identities on the residue classes `2i` modulo `2520`, `501 ≤ i < 511`. -/

namespace PolygonLines.FL

theorem cls_501 : classOK 1002 = true := by decide +kernel
theorem cls_502 : classOK 1004 = true := by decide +kernel
theorem cls_503 : classOK 1006 = true := by decide +kernel
theorem cls_504 : classOK 1008 = true := by decide +kernel
theorem cls_505 : classOK 1010 = true := by decide +kernel
theorem cls_506 : classOK 1012 = true := by decide +kernel
theorem cls_507 : classOK 1014 = true := by decide +kernel
theorem cls_508 : classOK 1016 = true := by decide +kernel
theorem cls_509 : classOK 1018 = true := by decide +kernel
theorem cls_510 : classOK 1020 = true := by decide +kernel

theorem class_501 : ∀ i, 501 ≤ i → i < 511 → classOK (2 * i) = true := by
  intro i h1 h2
  interval_cases i
  · exact cls_501
  · exact cls_502
  · exact cls_503
  · exact cls_504
  · exact cls_505
  · exact cls_506
  · exact cls_507
  · exact cls_508
  · exact cls_509
  · exact cls_510

end PolygonLines.FL
