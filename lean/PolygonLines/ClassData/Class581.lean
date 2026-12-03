import PolygonLines.ExtDefs

/-! Kernel checks of the identities on the residue classes `2i` modulo `2520`, `581 ≤ i < 591`. -/

namespace PolygonLines.FL

theorem cls_581 : classOK 1162 = true := by decide +kernel
theorem cls_582 : classOK 1164 = true := by decide +kernel
theorem cls_583 : classOK 1166 = true := by decide +kernel
theorem cls_584 : classOK 1168 = true := by decide +kernel
theorem cls_585 : classOK 1170 = true := by decide +kernel
theorem cls_586 : classOK 1172 = true := by decide +kernel
theorem cls_587 : classOK 1174 = true := by decide +kernel
theorem cls_588 : classOK 1176 = true := by decide +kernel
theorem cls_589 : classOK 1178 = true := by decide +kernel
theorem cls_590 : classOK 1180 = true := by decide +kernel

theorem class_581 : ∀ i, 581 ≤ i → i < 591 → classOK (2 * i) = true := by
  intro i h1 h2
  interval_cases i
  · exact cls_581
  · exact cls_582
  · exact cls_583
  · exact cls_584
  · exact cls_585
  · exact cls_586
  · exact cls_587
  · exact cls_588
  · exact cls_589
  · exact cls_590

end PolygonLines.FL
