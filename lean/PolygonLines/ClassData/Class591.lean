import PolygonLines.ExtDefs

/-! Kernel checks of the identities on the residue classes `2i` modulo `2520`, `591 ≤ i < 601`. -/

namespace PolygonLines.FL

theorem cls_591 : classOK 1182 = true := by decide +kernel
theorem cls_592 : classOK 1184 = true := by decide +kernel
theorem cls_593 : classOK 1186 = true := by decide +kernel
theorem cls_594 : classOK 1188 = true := by decide +kernel
theorem cls_595 : classOK 1190 = true := by decide +kernel
theorem cls_596 : classOK 1192 = true := by decide +kernel
theorem cls_597 : classOK 1194 = true := by decide +kernel
theorem cls_598 : classOK 1196 = true := by decide +kernel
theorem cls_599 : classOK 1198 = true := by decide +kernel
theorem cls_600 : classOK 1200 = true := by decide +kernel

theorem class_591 : ∀ i, 591 ≤ i → i < 601 → classOK (2 * i) = true := by
  intro i h1 h2
  interval_cases i
  · exact cls_591
  · exact cls_592
  · exact cls_593
  · exact cls_594
  · exact cls_595
  · exact cls_596
  · exact cls_597
  · exact cls_598
  · exact cls_599
  · exact cls_600

end PolygonLines.FL
