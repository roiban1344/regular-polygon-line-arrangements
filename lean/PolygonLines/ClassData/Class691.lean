import PolygonLines.ExtDefs

/-! Kernel checks of the identities on the residue classes `2i` modulo `2520`, `691 ≤ i < 701`. -/

namespace PolygonLines.FL

theorem cls_691 : classOK 1382 = true := by decide +kernel
theorem cls_692 : classOK 1384 = true := by decide +kernel
theorem cls_693 : classOK 1386 = true := by decide +kernel
theorem cls_694 : classOK 1388 = true := by decide +kernel
theorem cls_695 : classOK 1390 = true := by decide +kernel
theorem cls_696 : classOK 1392 = true := by decide +kernel
theorem cls_697 : classOK 1394 = true := by decide +kernel
theorem cls_698 : classOK 1396 = true := by decide +kernel
theorem cls_699 : classOK 1398 = true := by decide +kernel
theorem cls_700 : classOK 1400 = true := by decide +kernel

theorem class_691 : ∀ i, 691 ≤ i → i < 701 → classOK (2 * i) = true := by
  intro i h1 h2
  interval_cases i
  · exact cls_691
  · exact cls_692
  · exact cls_693
  · exact cls_694
  · exact cls_695
  · exact cls_696
  · exact cls_697
  · exact cls_698
  · exact cls_699
  · exact cls_700

end PolygonLines.FL
