import PolygonLines.ExtDefs

/-! Kernel checks of the identities on the residue classes `2i` modulo `2520`, `1191 ≤ i < 1201`. -/

namespace PolygonLines.FL

theorem cls_1191 : classOK 2382 = true := by decide +kernel
theorem cls_1192 : classOK 2384 = true := by decide +kernel
theorem cls_1193 : classOK 2386 = true := by decide +kernel
theorem cls_1194 : classOK 2388 = true := by decide +kernel
theorem cls_1195 : classOK 2390 = true := by decide +kernel
theorem cls_1196 : classOK 2392 = true := by decide +kernel
theorem cls_1197 : classOK 2394 = true := by decide +kernel
theorem cls_1198 : classOK 2396 = true := by decide +kernel
theorem cls_1199 : classOK 2398 = true := by decide +kernel
theorem cls_1200 : classOK 2400 = true := by decide +kernel

theorem class_1191 : ∀ i, 1191 ≤ i → i < 1201 → classOK (2 * i) = true := by
  intro i h1 h2
  interval_cases i
  · exact cls_1191
  · exact cls_1192
  · exact cls_1193
  · exact cls_1194
  · exact cls_1195
  · exact cls_1196
  · exact cls_1197
  · exact cls_1198
  · exact cls_1199
  · exact cls_1200

end PolygonLines.FL
