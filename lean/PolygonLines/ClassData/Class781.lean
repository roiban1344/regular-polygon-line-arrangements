import PolygonLines.ExtDefs

/-! Kernel checks of the identities on the residue classes `2i` modulo `2520`, `781 ≤ i < 791`. -/

namespace PolygonLines.FL

theorem cls_781 : classOK 1562 = true := by decide +kernel
theorem cls_782 : classOK 1564 = true := by decide +kernel
theorem cls_783 : classOK 1566 = true := by decide +kernel
theorem cls_784 : classOK 1568 = true := by decide +kernel
theorem cls_785 : classOK 1570 = true := by decide +kernel
theorem cls_786 : classOK 1572 = true := by decide +kernel
theorem cls_787 : classOK 1574 = true := by decide +kernel
theorem cls_788 : classOK 1576 = true := by decide +kernel
theorem cls_789 : classOK 1578 = true := by decide +kernel
theorem cls_790 : classOK 1580 = true := by decide +kernel

theorem class_781 : ∀ i, 781 ≤ i → i < 791 → classOK (2 * i) = true := by
  intro i h1 h2
  interval_cases i
  · exact cls_781
  · exact cls_782
  · exact cls_783
  · exact cls_784
  · exact cls_785
  · exact cls_786
  · exact cls_787
  · exact cls_788
  · exact cls_789
  · exact cls_790

end PolygonLines.FL
