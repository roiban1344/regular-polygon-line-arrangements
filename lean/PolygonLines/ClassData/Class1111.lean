import PolygonLines.ExtDefs

/-! Kernel checks of the identities on the residue classes `2i` modulo `2520`, `1111 ≤ i < 1121`. -/

namespace PolygonLines.FL

theorem cls_1111 : classOK 2222 = true := by decide +kernel
theorem cls_1112 : classOK 2224 = true := by decide +kernel
theorem cls_1113 : classOK 2226 = true := by decide +kernel
theorem cls_1114 : classOK 2228 = true := by decide +kernel
theorem cls_1115 : classOK 2230 = true := by decide +kernel
theorem cls_1116 : classOK 2232 = true := by decide +kernel
theorem cls_1117 : classOK 2234 = true := by decide +kernel
theorem cls_1118 : classOK 2236 = true := by decide +kernel
theorem cls_1119 : classOK 2238 = true := by decide +kernel
theorem cls_1120 : classOK 2240 = true := by decide +kernel

theorem class_1111 : ∀ i, 1111 ≤ i → i < 1121 → classOK (2 * i) = true := by
  intro i h1 h2
  interval_cases i
  · exact cls_1111
  · exact cls_1112
  · exact cls_1113
  · exact cls_1114
  · exact cls_1115
  · exact cls_1116
  · exact cls_1117
  · exact cls_1118
  · exact cls_1119
  · exact cls_1120

end PolygonLines.FL
