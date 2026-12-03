import PolygonLines.ExtDefs

/-! Kernel checks of the identities on the residue classes `2i` modulo `2520`, `791 ≤ i < 801`. -/

namespace PolygonLines.FL

theorem cls_791 : classOK 1582 = true := by decide +kernel
theorem cls_792 : classOK 1584 = true := by decide +kernel
theorem cls_793 : classOK 1586 = true := by decide +kernel
theorem cls_794 : classOK 1588 = true := by decide +kernel
theorem cls_795 : classOK 1590 = true := by decide +kernel
theorem cls_796 : classOK 1592 = true := by decide +kernel
theorem cls_797 : classOK 1594 = true := by decide +kernel
theorem cls_798 : classOK 1596 = true := by decide +kernel
theorem cls_799 : classOK 1598 = true := by decide +kernel
theorem cls_800 : classOK 1600 = true := by decide +kernel

theorem class_791 : ∀ i, 791 ≤ i → i < 801 → classOK (2 * i) = true := by
  intro i h1 h2
  interval_cases i
  · exact cls_791
  · exact cls_792
  · exact cls_793
  · exact cls_794
  · exact cls_795
  · exact cls_796
  · exact cls_797
  · exact cls_798
  · exact cls_799
  · exact cls_800

end PolygonLines.FL
