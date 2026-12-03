import PolygonLines.ExtDefs

/-! Kernel checks of the identities on the residue classes `2i` modulo `2520`, `951 ≤ i < 961`. -/

namespace PolygonLines.FL

theorem cls_951 : classOK 1902 = true := by decide +kernel
theorem cls_952 : classOK 1904 = true := by decide +kernel
theorem cls_953 : classOK 1906 = true := by decide +kernel
theorem cls_954 : classOK 1908 = true := by decide +kernel
theorem cls_955 : classOK 1910 = true := by decide +kernel
theorem cls_956 : classOK 1912 = true := by decide +kernel
theorem cls_957 : classOK 1914 = true := by decide +kernel
theorem cls_958 : classOK 1916 = true := by decide +kernel
theorem cls_959 : classOK 1918 = true := by decide +kernel
theorem cls_960 : classOK 1920 = true := by decide +kernel

theorem class_951 : ∀ i, 951 ≤ i → i < 961 → classOK (2 * i) = true := by
  intro i h1 h2
  interval_cases i
  · exact cls_951
  · exact cls_952
  · exact cls_953
  · exact cls_954
  · exact cls_955
  · exact cls_956
  · exact cls_957
  · exact cls_958
  · exact cls_959
  · exact cls_960

end PolygonLines.FL
