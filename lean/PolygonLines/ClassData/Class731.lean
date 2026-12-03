import PolygonLines.ExtDefs

/-! Kernel checks of the identities on the residue classes `2i` modulo `2520`, `731 ≤ i < 741`. -/

namespace PolygonLines.FL

theorem cls_731 : classOK 1462 = true := by decide +kernel
theorem cls_732 : classOK 1464 = true := by decide +kernel
theorem cls_733 : classOK 1466 = true := by decide +kernel
theorem cls_734 : classOK 1468 = true := by decide +kernel
theorem cls_735 : classOK 1470 = true := by decide +kernel
theorem cls_736 : classOK 1472 = true := by decide +kernel
theorem cls_737 : classOK 1474 = true := by decide +kernel
theorem cls_738 : classOK 1476 = true := by decide +kernel
theorem cls_739 : classOK 1478 = true := by decide +kernel
theorem cls_740 : classOK 1480 = true := by decide +kernel

theorem class_731 : ∀ i, 731 ≤ i → i < 741 → classOK (2 * i) = true := by
  intro i h1 h2
  interval_cases i
  · exact cls_731
  · exact cls_732
  · exact cls_733
  · exact cls_734
  · exact cls_735
  · exact cls_736
  · exact cls_737
  · exact cls_738
  · exact cls_739
  · exact cls_740

end PolygonLines.FL
