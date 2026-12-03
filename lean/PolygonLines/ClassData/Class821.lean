import PolygonLines.ExtDefs

/-! Kernel checks of the identities on the residue classes `2i` modulo `2520`, `821 ≤ i < 831`. -/

namespace PolygonLines.FL

theorem cls_821 : classOK 1642 = true := by decide +kernel
theorem cls_822 : classOK 1644 = true := by decide +kernel
theorem cls_823 : classOK 1646 = true := by decide +kernel
theorem cls_824 : classOK 1648 = true := by decide +kernel
theorem cls_825 : classOK 1650 = true := by decide +kernel
theorem cls_826 : classOK 1652 = true := by decide +kernel
theorem cls_827 : classOK 1654 = true := by decide +kernel
theorem cls_828 : classOK 1656 = true := by decide +kernel
theorem cls_829 : classOK 1658 = true := by decide +kernel
theorem cls_830 : classOK 1660 = true := by decide +kernel

theorem class_821 : ∀ i, 821 ≤ i → i < 831 → classOK (2 * i) = true := by
  intro i h1 h2
  interval_cases i
  · exact cls_821
  · exact cls_822
  · exact cls_823
  · exact cls_824
  · exact cls_825
  · exact cls_826
  · exact cls_827
  · exact cls_828
  · exact cls_829
  · exact cls_830

end PolygonLines.FL
