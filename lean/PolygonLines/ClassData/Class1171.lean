import PolygonLines.ExtDefs

/-! Kernel checks of the identities on the residue classes `2i` modulo `2520`, `1171 ≤ i < 1181`. -/

namespace PolygonLines.FL

theorem cls_1171 : classOK 2342 = true := by decide +kernel
theorem cls_1172 : classOK 2344 = true := by decide +kernel
theorem cls_1173 : classOK 2346 = true := by decide +kernel
theorem cls_1174 : classOK 2348 = true := by decide +kernel
theorem cls_1175 : classOK 2350 = true := by decide +kernel
theorem cls_1176 : classOK 2352 = true := by decide +kernel
theorem cls_1177 : classOK 2354 = true := by decide +kernel
theorem cls_1178 : classOK 2356 = true := by decide +kernel
theorem cls_1179 : classOK 2358 = true := by decide +kernel
theorem cls_1180 : classOK 2360 = true := by decide +kernel

theorem class_1171 : ∀ i, 1171 ≤ i → i < 1181 → classOK (2 * i) = true := by
  intro i h1 h2
  interval_cases i
  · exact cls_1171
  · exact cls_1172
  · exact cls_1173
  · exact cls_1174
  · exact cls_1175
  · exact cls_1176
  · exact cls_1177
  · exact cls_1178
  · exact cls_1179
  · exact cls_1180

end PolygonLines.FL
