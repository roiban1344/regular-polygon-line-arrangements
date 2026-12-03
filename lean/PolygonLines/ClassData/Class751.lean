import PolygonLines.ExtDefs

/-! Kernel checks of the identities on the residue classes `2i` modulo `2520`, `751 ≤ i < 761`. -/

namespace PolygonLines.FL

theorem cls_751 : classOK 1502 = true := by decide +kernel
theorem cls_752 : classOK 1504 = true := by decide +kernel
theorem cls_753 : classOK 1506 = true := by decide +kernel
theorem cls_754 : classOK 1508 = true := by decide +kernel
theorem cls_755 : classOK 1510 = true := by decide +kernel
theorem cls_756 : classOK 1512 = true := by decide +kernel
theorem cls_757 : classOK 1514 = true := by decide +kernel
theorem cls_758 : classOK 1516 = true := by decide +kernel
theorem cls_759 : classOK 1518 = true := by decide +kernel
theorem cls_760 : classOK 1520 = true := by decide +kernel

theorem class_751 : ∀ i, 751 ≤ i → i < 761 → classOK (2 * i) = true := by
  intro i h1 h2
  interval_cases i
  · exact cls_751
  · exact cls_752
  · exact cls_753
  · exact cls_754
  · exact cls_755
  · exact cls_756
  · exact cls_757
  · exact cls_758
  · exact cls_759
  · exact cls_760

end PolygonLines.FL
