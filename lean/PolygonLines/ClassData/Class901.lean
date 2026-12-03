import PolygonLines.ExtDefs

/-! Kernel checks of the identities on the residue classes `2i` modulo `2520`, `901 ≤ i < 911`. -/

namespace PolygonLines.FL

theorem cls_901 : classOK 1802 = true := by decide +kernel
theorem cls_902 : classOK 1804 = true := by decide +kernel
theorem cls_903 : classOK 1806 = true := by decide +kernel
theorem cls_904 : classOK 1808 = true := by decide +kernel
theorem cls_905 : classOK 1810 = true := by decide +kernel
theorem cls_906 : classOK 1812 = true := by decide +kernel
theorem cls_907 : classOK 1814 = true := by decide +kernel
theorem cls_908 : classOK 1816 = true := by decide +kernel
theorem cls_909 : classOK 1818 = true := by decide +kernel
theorem cls_910 : classOK 1820 = true := by decide +kernel

theorem class_901 : ∀ i, 901 ≤ i → i < 911 → classOK (2 * i) = true := by
  intro i h1 h2
  interval_cases i
  · exact cls_901
  · exact cls_902
  · exact cls_903
  · exact cls_904
  · exact cls_905
  · exact cls_906
  · exact cls_907
  · exact cls_908
  · exact cls_909
  · exact cls_910

end PolygonLines.FL
