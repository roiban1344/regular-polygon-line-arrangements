import PolygonLines.ExtDefs

/-! Kernel checks of the identities on the residue classes `2i` modulo `2520`, `1131 ≤ i < 1141`. -/

namespace PolygonLines.FL

theorem cls_1131 : classOK 2262 = true := by decide +kernel
theorem cls_1132 : classOK 2264 = true := by decide +kernel
theorem cls_1133 : classOK 2266 = true := by decide +kernel
theorem cls_1134 : classOK 2268 = true := by decide +kernel
theorem cls_1135 : classOK 2270 = true := by decide +kernel
theorem cls_1136 : classOK 2272 = true := by decide +kernel
theorem cls_1137 : classOK 2274 = true := by decide +kernel
theorem cls_1138 : classOK 2276 = true := by decide +kernel
theorem cls_1139 : classOK 2278 = true := by decide +kernel
theorem cls_1140 : classOK 2280 = true := by decide +kernel

theorem class_1131 : ∀ i, 1131 ≤ i → i < 1141 → classOK (2 * i) = true := by
  intro i h1 h2
  interval_cases i
  · exact cls_1131
  · exact cls_1132
  · exact cls_1133
  · exact cls_1134
  · exact cls_1135
  · exact cls_1136
  · exact cls_1137
  · exact cls_1138
  · exact cls_1139
  · exact cls_1140

end PolygonLines.FL
