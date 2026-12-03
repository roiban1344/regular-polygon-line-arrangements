import PolygonLines.ExtDefs

/-! Kernel checks of the identities on the residue classes `2i` modulo `2520`, `1061 ≤ i < 1071`. -/

namespace PolygonLines.FL

theorem cls_1061 : classOK 2122 = true := by decide +kernel
theorem cls_1062 : classOK 2124 = true := by decide +kernel
theorem cls_1063 : classOK 2126 = true := by decide +kernel
theorem cls_1064 : classOK 2128 = true := by decide +kernel
theorem cls_1065 : classOK 2130 = true := by decide +kernel
theorem cls_1066 : classOK 2132 = true := by decide +kernel
theorem cls_1067 : classOK 2134 = true := by decide +kernel
theorem cls_1068 : classOK 2136 = true := by decide +kernel
theorem cls_1069 : classOK 2138 = true := by decide +kernel
theorem cls_1070 : classOK 2140 = true := by decide +kernel

theorem class_1061 : ∀ i, 1061 ≤ i → i < 1071 → classOK (2 * i) = true := by
  intro i h1 h2
  interval_cases i
  · exact cls_1061
  · exact cls_1062
  · exact cls_1063
  · exact cls_1064
  · exact cls_1065
  · exact cls_1066
  · exact cls_1067
  · exact cls_1068
  · exact cls_1069
  · exact cls_1070

end PolygonLines.FL
