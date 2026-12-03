import PolygonLines.ExtDefs

/-! Kernel checks of the identities on the residue classes `2i` modulo `2520`, `1221 ≤ i < 1231`. -/

namespace PolygonLines.FL

theorem cls_1221 : classOK 2442 = true := by decide +kernel
theorem cls_1222 : classOK 2444 = true := by decide +kernel
theorem cls_1223 : classOK 2446 = true := by decide +kernel
theorem cls_1224 : classOK 2448 = true := by decide +kernel
theorem cls_1225 : classOK 2450 = true := by decide +kernel
theorem cls_1226 : classOK 2452 = true := by decide +kernel
theorem cls_1227 : classOK 2454 = true := by decide +kernel
theorem cls_1228 : classOK 2456 = true := by decide +kernel
theorem cls_1229 : classOK 2458 = true := by decide +kernel
theorem cls_1230 : classOK 2460 = true := by decide +kernel

theorem class_1221 : ∀ i, 1221 ≤ i → i < 1231 → classOK (2 * i) = true := by
  intro i h1 h2
  interval_cases i
  · exact cls_1221
  · exact cls_1222
  · exact cls_1223
  · exact cls_1224
  · exact cls_1225
  · exact cls_1226
  · exact cls_1227
  · exact cls_1228
  · exact cls_1229
  · exact cls_1230

end PolygonLines.FL
