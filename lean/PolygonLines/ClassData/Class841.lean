import PolygonLines.ExtDefs

/-! Kernel checks of the identities on the residue classes `2i` modulo `2520`, `841 ≤ i < 851`. -/

namespace PolygonLines.FL

theorem cls_841 : classOK 1682 = true := by decide +kernel
theorem cls_842 : classOK 1684 = true := by decide +kernel
theorem cls_843 : classOK 1686 = true := by decide +kernel
theorem cls_844 : classOK 1688 = true := by decide +kernel
theorem cls_845 : classOK 1690 = true := by decide +kernel
theorem cls_846 : classOK 1692 = true := by decide +kernel
theorem cls_847 : classOK 1694 = true := by decide +kernel
theorem cls_848 : classOK 1696 = true := by decide +kernel
theorem cls_849 : classOK 1698 = true := by decide +kernel
theorem cls_850 : classOK 1700 = true := by decide +kernel

theorem class_841 : ∀ i, 841 ≤ i → i < 851 → classOK (2 * i) = true := by
  intro i h1 h2
  interval_cases i
  · exact cls_841
  · exact cls_842
  · exact cls_843
  · exact cls_844
  · exact cls_845
  · exact cls_846
  · exact cls_847
  · exact cls_848
  · exact cls_849
  · exact cls_850

end PolygonLines.FL
