import PolygonLines.ExtDefs

/-! Kernel checks of the identities on the residue classes `2i` modulo `2520`, `541 ≤ i < 551`. -/

namespace PolygonLines.FL

theorem cls_541 : classOK 1082 = true := by decide +kernel
theorem cls_542 : classOK 1084 = true := by decide +kernel
theorem cls_543 : classOK 1086 = true := by decide +kernel
theorem cls_544 : classOK 1088 = true := by decide +kernel
theorem cls_545 : classOK 1090 = true := by decide +kernel
theorem cls_546 : classOK 1092 = true := by decide +kernel
theorem cls_547 : classOK 1094 = true := by decide +kernel
theorem cls_548 : classOK 1096 = true := by decide +kernel
theorem cls_549 : classOK 1098 = true := by decide +kernel
theorem cls_550 : classOK 1100 = true := by decide +kernel

theorem class_541 : ∀ i, 541 ≤ i → i < 551 → classOK (2 * i) = true := by
  intro i h1 h2
  interval_cases i
  · exact cls_541
  · exact cls_542
  · exact cls_543
  · exact cls_544
  · exact cls_545
  · exact cls_546
  · exact cls_547
  · exact cls_548
  · exact cls_549
  · exact cls_550

end PolygonLines.FL
