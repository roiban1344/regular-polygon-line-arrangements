import PolygonLines.ExtDefs

/-! Kernel checks of the identities on the residue classes `2i` modulo `2520`, `861 ≤ i < 871`. -/

namespace PolygonLines.FL

theorem cls_861 : classOK 1722 = true := by decide +kernel
theorem cls_862 : classOK 1724 = true := by decide +kernel
theorem cls_863 : classOK 1726 = true := by decide +kernel
theorem cls_864 : classOK 1728 = true := by decide +kernel
theorem cls_865 : classOK 1730 = true := by decide +kernel
theorem cls_866 : classOK 1732 = true := by decide +kernel
theorem cls_867 : classOK 1734 = true := by decide +kernel
theorem cls_868 : classOK 1736 = true := by decide +kernel
theorem cls_869 : classOK 1738 = true := by decide +kernel
theorem cls_870 : classOK 1740 = true := by decide +kernel

theorem class_861 : ∀ i, 861 ≤ i → i < 871 → classOK (2 * i) = true := by
  intro i h1 h2
  interval_cases i
  · exact cls_861
  · exact cls_862
  · exact cls_863
  · exact cls_864
  · exact cls_865
  · exact cls_866
  · exact cls_867
  · exact cls_868
  · exact cls_869
  · exact cls_870

end PolygonLines.FL
