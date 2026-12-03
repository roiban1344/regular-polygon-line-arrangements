import PolygonLines.ExtDefs

/-! Kernel checks of the identities on the residue classes `2i` modulo `2520`, `571 ≤ i < 581`. -/

namespace PolygonLines.FL

theorem cls_571 : classOK 1142 = true := by decide +kernel
theorem cls_572 : classOK 1144 = true := by decide +kernel
theorem cls_573 : classOK 1146 = true := by decide +kernel
theorem cls_574 : classOK 1148 = true := by decide +kernel
theorem cls_575 : classOK 1150 = true := by decide +kernel
theorem cls_576 : classOK 1152 = true := by decide +kernel
theorem cls_577 : classOK 1154 = true := by decide +kernel
theorem cls_578 : classOK 1156 = true := by decide +kernel
theorem cls_579 : classOK 1158 = true := by decide +kernel
theorem cls_580 : classOK 1160 = true := by decide +kernel

theorem class_571 : ∀ i, 571 ≤ i → i < 581 → classOK (2 * i) = true := by
  intro i h1 h2
  interval_cases i
  · exact cls_571
  · exact cls_572
  · exact cls_573
  · exact cls_574
  · exact cls_575
  · exact cls_576
  · exact cls_577
  · exact cls_578
  · exact cls_579
  · exact cls_580

end PolygonLines.FL
