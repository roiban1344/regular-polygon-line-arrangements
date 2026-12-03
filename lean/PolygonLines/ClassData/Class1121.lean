import PolygonLines.ExtDefs

/-! Kernel checks of the identities on the residue classes `2i` modulo `2520`, `1121 ≤ i < 1131`. -/

namespace PolygonLines.FL

theorem cls_1121 : classOK 2242 = true := by decide +kernel
theorem cls_1122 : classOK 2244 = true := by decide +kernel
theorem cls_1123 : classOK 2246 = true := by decide +kernel
theorem cls_1124 : classOK 2248 = true := by decide +kernel
theorem cls_1125 : classOK 2250 = true := by decide +kernel
theorem cls_1126 : classOK 2252 = true := by decide +kernel
theorem cls_1127 : classOK 2254 = true := by decide +kernel
theorem cls_1128 : classOK 2256 = true := by decide +kernel
theorem cls_1129 : classOK 2258 = true := by decide +kernel
theorem cls_1130 : classOK 2260 = true := by decide +kernel

theorem class_1121 : ∀ i, 1121 ≤ i → i < 1131 → classOK (2 * i) = true := by
  intro i h1 h2
  interval_cases i
  · exact cls_1121
  · exact cls_1122
  · exact cls_1123
  · exact cls_1124
  · exact cls_1125
  · exact cls_1126
  · exact cls_1127
  · exact cls_1128
  · exact cls_1129
  · exact cls_1130

end PolygonLines.FL
