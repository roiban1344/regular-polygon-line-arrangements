import PolygonLines.ExtDefs

/-! Kernel checks of the identities on the residue classes `2i` modulo `2520`, `1031 ≤ i < 1041`. -/

namespace PolygonLines.FL

theorem cls_1031 : classOK 2062 = true := by decide +kernel
theorem cls_1032 : classOK 2064 = true := by decide +kernel
theorem cls_1033 : classOK 2066 = true := by decide +kernel
theorem cls_1034 : classOK 2068 = true := by decide +kernel
theorem cls_1035 : classOK 2070 = true := by decide +kernel
theorem cls_1036 : classOK 2072 = true := by decide +kernel
theorem cls_1037 : classOK 2074 = true := by decide +kernel
theorem cls_1038 : classOK 2076 = true := by decide +kernel
theorem cls_1039 : classOK 2078 = true := by decide +kernel
theorem cls_1040 : classOK 2080 = true := by decide +kernel

theorem class_1031 : ∀ i, 1031 ≤ i → i < 1041 → classOK (2 * i) = true := by
  intro i h1 h2
  interval_cases i
  · exact cls_1031
  · exact cls_1032
  · exact cls_1033
  · exact cls_1034
  · exact cls_1035
  · exact cls_1036
  · exact cls_1037
  · exact cls_1038
  · exact cls_1039
  · exact cls_1040

end PolygonLines.FL
