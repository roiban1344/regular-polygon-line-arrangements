import PolygonLines.ExtDefs

/-! Kernel checks of the identities on the residue classes `2i` modulo `2520`, `1141 ≤ i < 1151`. -/

namespace PolygonLines.FL

theorem cls_1141 : classOK 2282 = true := by decide +kernel
theorem cls_1142 : classOK 2284 = true := by decide +kernel
theorem cls_1143 : classOK 2286 = true := by decide +kernel
theorem cls_1144 : classOK 2288 = true := by decide +kernel
theorem cls_1145 : classOK 2290 = true := by decide +kernel
theorem cls_1146 : classOK 2292 = true := by decide +kernel
theorem cls_1147 : classOK 2294 = true := by decide +kernel
theorem cls_1148 : classOK 2296 = true := by decide +kernel
theorem cls_1149 : classOK 2298 = true := by decide +kernel
theorem cls_1150 : classOK 2300 = true := by decide +kernel

theorem class_1141 : ∀ i, 1141 ≤ i → i < 1151 → classOK (2 * i) = true := by
  intro i h1 h2
  interval_cases i
  · exact cls_1141
  · exact cls_1142
  · exact cls_1143
  · exact cls_1144
  · exact cls_1145
  · exact cls_1146
  · exact cls_1147
  · exact cls_1148
  · exact cls_1149
  · exact cls_1150

end PolygonLines.FL
