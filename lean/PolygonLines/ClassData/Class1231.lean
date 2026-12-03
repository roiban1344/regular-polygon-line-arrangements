import PolygonLines.ExtDefs

/-! Kernel checks of the identities on the residue classes `2i` modulo `2520`, `1231 ≤ i < 1241`. -/

namespace PolygonLines.FL

theorem cls_1231 : classOK 2462 = true := by decide +kernel
theorem cls_1232 : classOK 2464 = true := by decide +kernel
theorem cls_1233 : classOK 2466 = true := by decide +kernel
theorem cls_1234 : classOK 2468 = true := by decide +kernel
theorem cls_1235 : classOK 2470 = true := by decide +kernel
theorem cls_1236 : classOK 2472 = true := by decide +kernel
theorem cls_1237 : classOK 2474 = true := by decide +kernel
theorem cls_1238 : classOK 2476 = true := by decide +kernel
theorem cls_1239 : classOK 2478 = true := by decide +kernel
theorem cls_1240 : classOK 2480 = true := by decide +kernel

theorem class_1231 : ∀ i, 1231 ≤ i → i < 1241 → classOK (2 * i) = true := by
  intro i h1 h2
  interval_cases i
  · exact cls_1231
  · exact cls_1232
  · exact cls_1233
  · exact cls_1234
  · exact cls_1235
  · exact cls_1236
  · exact cls_1237
  · exact cls_1238
  · exact cls_1239
  · exact cls_1240

end PolygonLines.FL
