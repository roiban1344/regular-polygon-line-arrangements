import PolygonLines.ExtDefs

/-! Kernel checks of the identities on the residue classes `2i` modulo `2520`, `891 ≤ i < 901`. -/

namespace PolygonLines.FL

theorem cls_891 : classOK 1782 = true := by decide +kernel
theorem cls_892 : classOK 1784 = true := by decide +kernel
theorem cls_893 : classOK 1786 = true := by decide +kernel
theorem cls_894 : classOK 1788 = true := by decide +kernel
theorem cls_895 : classOK 1790 = true := by decide +kernel
theorem cls_896 : classOK 1792 = true := by decide +kernel
theorem cls_897 : classOK 1794 = true := by decide +kernel
theorem cls_898 : classOK 1796 = true := by decide +kernel
theorem cls_899 : classOK 1798 = true := by decide +kernel
theorem cls_900 : classOK 1800 = true := by decide +kernel

theorem class_891 : ∀ i, 891 ≤ i → i < 901 → classOK (2 * i) = true := by
  intro i h1 h2
  interval_cases i
  · exact cls_891
  · exact cls_892
  · exact cls_893
  · exact cls_894
  · exact cls_895
  · exact cls_896
  · exact cls_897
  · exact cls_898
  · exact cls_899
  · exact cls_900

end PolygonLines.FL
