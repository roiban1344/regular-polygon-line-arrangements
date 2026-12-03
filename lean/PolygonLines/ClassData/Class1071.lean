import PolygonLines.ExtDefs

/-! Kernel checks of the identities on the residue classes `2i` modulo `2520`, `1071 ≤ i < 1081`. -/

namespace PolygonLines.FL

theorem cls_1071 : classOK 2142 = true := by decide +kernel
theorem cls_1072 : classOK 2144 = true := by decide +kernel
theorem cls_1073 : classOK 2146 = true := by decide +kernel
theorem cls_1074 : classOK 2148 = true := by decide +kernel
theorem cls_1075 : classOK 2150 = true := by decide +kernel
theorem cls_1076 : classOK 2152 = true := by decide +kernel
theorem cls_1077 : classOK 2154 = true := by decide +kernel
theorem cls_1078 : classOK 2156 = true := by decide +kernel
theorem cls_1079 : classOK 2158 = true := by decide +kernel
theorem cls_1080 : classOK 2160 = true := by decide +kernel

theorem class_1071 : ∀ i, 1071 ≤ i → i < 1081 → classOK (2 * i) = true := by
  intro i h1 h2
  interval_cases i
  · exact cls_1071
  · exact cls_1072
  · exact cls_1073
  · exact cls_1074
  · exact cls_1075
  · exact cls_1076
  · exact cls_1077
  · exact cls_1078
  · exact cls_1079
  · exact cls_1080

end PolygonLines.FL
