import PolygonLines.ExtDefs

/-! Kernel checks of the identities on the residue classes `2i` modulo `2520`, `761 ≤ i < 771`. -/

namespace PolygonLines.FL

theorem cls_761 : classOK 1522 = true := by decide +kernel
theorem cls_762 : classOK 1524 = true := by decide +kernel
theorem cls_763 : classOK 1526 = true := by decide +kernel
theorem cls_764 : classOK 1528 = true := by decide +kernel
theorem cls_765 : classOK 1530 = true := by decide +kernel
theorem cls_766 : classOK 1532 = true := by decide +kernel
theorem cls_767 : classOK 1534 = true := by decide +kernel
theorem cls_768 : classOK 1536 = true := by decide +kernel
theorem cls_769 : classOK 1538 = true := by decide +kernel
theorem cls_770 : classOK 1540 = true := by decide +kernel

theorem class_761 : ∀ i, 761 ≤ i → i < 771 → classOK (2 * i) = true := by
  intro i h1 h2
  interval_cases i
  · exact cls_761
  · exact cls_762
  · exact cls_763
  · exact cls_764
  · exact cls_765
  · exact cls_766
  · exact cls_767
  · exact cls_768
  · exact cls_769
  · exact cls_770

end PolygonLines.FL
