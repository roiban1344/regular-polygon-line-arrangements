import PolygonLines.ExtDefs

/-! Kernel checks of the identities on the residue classes `2i` modulo `2520`, `831 ≤ i < 841`. -/

namespace PolygonLines.FL

theorem cls_831 : classOK 1662 = true := by decide +kernel
theorem cls_832 : classOK 1664 = true := by decide +kernel
theorem cls_833 : classOK 1666 = true := by decide +kernel
theorem cls_834 : classOK 1668 = true := by decide +kernel
theorem cls_835 : classOK 1670 = true := by decide +kernel
theorem cls_836 : classOK 1672 = true := by decide +kernel
theorem cls_837 : classOK 1674 = true := by decide +kernel
theorem cls_838 : classOK 1676 = true := by decide +kernel
theorem cls_839 : classOK 1678 = true := by decide +kernel
theorem cls_840 : classOK 1680 = true := by decide +kernel

theorem class_831 : ∀ i, 831 ≤ i → i < 841 → classOK (2 * i) = true := by
  intro i h1 h2
  interval_cases i
  · exact cls_831
  · exact cls_832
  · exact cls_833
  · exact cls_834
  · exact cls_835
  · exact cls_836
  · exact cls_837
  · exact cls_838
  · exact cls_839
  · exact cls_840

end PolygonLines.FL
