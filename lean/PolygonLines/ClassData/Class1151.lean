import PolygonLines.ExtDefs

/-! Kernel checks of the identities on the residue classes `2i` modulo `2520`, `1151 ≤ i < 1161`. -/

namespace PolygonLines.FL

theorem cls_1151 : classOK 2302 = true := by decide +kernel
theorem cls_1152 : classOK 2304 = true := by decide +kernel
theorem cls_1153 : classOK 2306 = true := by decide +kernel
theorem cls_1154 : classOK 2308 = true := by decide +kernel
theorem cls_1155 : classOK 2310 = true := by decide +kernel
theorem cls_1156 : classOK 2312 = true := by decide +kernel
theorem cls_1157 : classOK 2314 = true := by decide +kernel
theorem cls_1158 : classOK 2316 = true := by decide +kernel
theorem cls_1159 : classOK 2318 = true := by decide +kernel
theorem cls_1160 : classOK 2320 = true := by decide +kernel

theorem class_1151 : ∀ i, 1151 ≤ i → i < 1161 → classOK (2 * i) = true := by
  intro i h1 h2
  interval_cases i
  · exact cls_1151
  · exact cls_1152
  · exact cls_1153
  · exact cls_1154
  · exact cls_1155
  · exact cls_1156
  · exact cls_1157
  · exact cls_1158
  · exact cls_1159
  · exact cls_1160

end PolygonLines.FL
