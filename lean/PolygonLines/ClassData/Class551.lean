import PolygonLines.ExtDefs

/-! Kernel checks of the identities on the residue classes `2i` modulo `2520`, `551 ≤ i < 561`. -/

namespace PolygonLines.FL

theorem cls_551 : classOK 1102 = true := by decide +kernel
theorem cls_552 : classOK 1104 = true := by decide +kernel
theorem cls_553 : classOK 1106 = true := by decide +kernel
theorem cls_554 : classOK 1108 = true := by decide +kernel
theorem cls_555 : classOK 1110 = true := by decide +kernel
theorem cls_556 : classOK 1112 = true := by decide +kernel
theorem cls_557 : classOK 1114 = true := by decide +kernel
theorem cls_558 : classOK 1116 = true := by decide +kernel
theorem cls_559 : classOK 1118 = true := by decide +kernel
theorem cls_560 : classOK 1120 = true := by decide +kernel

theorem class_551 : ∀ i, 551 ≤ i → i < 561 → classOK (2 * i) = true := by
  intro i h1 h2
  interval_cases i
  · exact cls_551
  · exact cls_552
  · exact cls_553
  · exact cls_554
  · exact cls_555
  · exact cls_556
  · exact cls_557
  · exact cls_558
  · exact cls_559
  · exact cls_560

end PolygonLines.FL
