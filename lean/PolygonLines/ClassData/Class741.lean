import PolygonLines.ExtDefs

/-! Kernel checks of the identities on the residue classes `2i` modulo `2520`, `741 ≤ i < 751`. -/

namespace PolygonLines.FL

theorem cls_741 : classOK 1482 = true := by decide +kernel
theorem cls_742 : classOK 1484 = true := by decide +kernel
theorem cls_743 : classOK 1486 = true := by decide +kernel
theorem cls_744 : classOK 1488 = true := by decide +kernel
theorem cls_745 : classOK 1490 = true := by decide +kernel
theorem cls_746 : classOK 1492 = true := by decide +kernel
theorem cls_747 : classOK 1494 = true := by decide +kernel
theorem cls_748 : classOK 1496 = true := by decide +kernel
theorem cls_749 : classOK 1498 = true := by decide +kernel
theorem cls_750 : classOK 1500 = true := by decide +kernel

theorem class_741 : ∀ i, 741 ≤ i → i < 751 → classOK (2 * i) = true := by
  intro i h1 h2
  interval_cases i
  · exact cls_741
  · exact cls_742
  · exact cls_743
  · exact cls_744
  · exact cls_745
  · exact cls_746
  · exact cls_747
  · exact cls_748
  · exact cls_749
  · exact cls_750

end PolygonLines.FL
