import PolygonLines.ExtDefs

/-! Kernel checks of the identities on the residue classes `2i` modulo `2520`, `1241 ≤ i < 1251`. -/

namespace PolygonLines.FL

theorem cls_1241 : classOK 2482 = true := by decide +kernel
theorem cls_1242 : classOK 2484 = true := by decide +kernel
theorem cls_1243 : classOK 2486 = true := by decide +kernel
theorem cls_1244 : classOK 2488 = true := by decide +kernel
theorem cls_1245 : classOK 2490 = true := by decide +kernel
theorem cls_1246 : classOK 2492 = true := by decide +kernel
theorem cls_1247 : classOK 2494 = true := by decide +kernel
theorem cls_1248 : classOK 2496 = true := by decide +kernel
theorem cls_1249 : classOK 2498 = true := by decide +kernel
theorem cls_1250 : classOK 2500 = true := by decide +kernel

theorem class_1241 : ∀ i, 1241 ≤ i → i < 1251 → classOK (2 * i) = true := by
  intro i h1 h2
  interval_cases i
  · exact cls_1241
  · exact cls_1242
  · exact cls_1243
  · exact cls_1244
  · exact cls_1245
  · exact cls_1246
  · exact cls_1247
  · exact cls_1248
  · exact cls_1249
  · exact cls_1250

end PolygonLines.FL
