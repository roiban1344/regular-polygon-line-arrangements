import PolygonLines.ExtDefs

/-! Kernel checks of the identities on the residue classes `2i` modulo `2520`, `771 ≤ i < 781`. -/

namespace PolygonLines.FL

theorem cls_771 : classOK 1542 = true := by decide +kernel
theorem cls_772 : classOK 1544 = true := by decide +kernel
theorem cls_773 : classOK 1546 = true := by decide +kernel
theorem cls_774 : classOK 1548 = true := by decide +kernel
theorem cls_775 : classOK 1550 = true := by decide +kernel
theorem cls_776 : classOK 1552 = true := by decide +kernel
theorem cls_777 : classOK 1554 = true := by decide +kernel
theorem cls_778 : classOK 1556 = true := by decide +kernel
theorem cls_779 : classOK 1558 = true := by decide +kernel
theorem cls_780 : classOK 1560 = true := by decide +kernel

theorem class_771 : ∀ i, 771 ≤ i → i < 781 → classOK (2 * i) = true := by
  intro i h1 h2
  interval_cases i
  · exact cls_771
  · exact cls_772
  · exact cls_773
  · exact cls_774
  · exact cls_775
  · exact cls_776
  · exact cls_777
  · exact cls_778
  · exact cls_779
  · exact cls_780

end PolygonLines.FL
