import PolygonLines.ExtDefs

/-! Kernel checks of the identities on the residue classes `2i` modulo `2520`, `1091 ≤ i < 1101`. -/

namespace PolygonLines.FL

theorem cls_1091 : classOK 2182 = true := by decide +kernel
theorem cls_1092 : classOK 2184 = true := by decide +kernel
theorem cls_1093 : classOK 2186 = true := by decide +kernel
theorem cls_1094 : classOK 2188 = true := by decide +kernel
theorem cls_1095 : classOK 2190 = true := by decide +kernel
theorem cls_1096 : classOK 2192 = true := by decide +kernel
theorem cls_1097 : classOK 2194 = true := by decide +kernel
theorem cls_1098 : classOK 2196 = true := by decide +kernel
theorem cls_1099 : classOK 2198 = true := by decide +kernel
theorem cls_1100 : classOK 2200 = true := by decide +kernel

theorem class_1091 : ∀ i, 1091 ≤ i → i < 1101 → classOK (2 * i) = true := by
  intro i h1 h2
  interval_cases i
  · exact cls_1091
  · exact cls_1092
  · exact cls_1093
  · exact cls_1094
  · exact cls_1095
  · exact cls_1096
  · exact cls_1097
  · exact cls_1098
  · exact cls_1099
  · exact cls_1100

end PolygonLines.FL
