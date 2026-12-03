import PolygonLines.ExtDefs

/-! Kernel checks of the identities on the residue classes `2i` modulo `2520`, `561 ≤ i < 571`. -/

namespace PolygonLines.FL

theorem cls_561 : classOK 1122 = true := by decide +kernel
theorem cls_562 : classOK 1124 = true := by decide +kernel
theorem cls_563 : classOK 1126 = true := by decide +kernel
theorem cls_564 : classOK 1128 = true := by decide +kernel
theorem cls_565 : classOK 1130 = true := by decide +kernel
theorem cls_566 : classOK 1132 = true := by decide +kernel
theorem cls_567 : classOK 1134 = true := by decide +kernel
theorem cls_568 : classOK 1136 = true := by decide +kernel
theorem cls_569 : classOK 1138 = true := by decide +kernel
theorem cls_570 : classOK 1140 = true := by decide +kernel

theorem class_561 : ∀ i, 561 ≤ i → i < 571 → classOK (2 * i) = true := by
  intro i h1 h2
  interval_cases i
  · exact cls_561
  · exact cls_562
  · exact cls_563
  · exact cls_564
  · exact cls_565
  · exact cls_566
  · exact cls_567
  · exact cls_568
  · exact cls_569
  · exact cls_570

end PolygonLines.FL
