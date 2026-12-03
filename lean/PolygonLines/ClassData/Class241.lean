import PolygonLines.ExtDefs

/-! Kernel checks of the identities on the residue classes `2i` modulo `2520`, `241 ≤ i < 251`. -/

namespace PolygonLines.FL

theorem cls_241 : classOK 482 = true := by decide +kernel
theorem cls_242 : classOK 484 = true := by decide +kernel
theorem cls_243 : classOK 486 = true := by decide +kernel
theorem cls_244 : classOK 488 = true := by decide +kernel
theorem cls_245 : classOK 490 = true := by decide +kernel
theorem cls_246 : classOK 492 = true := by decide +kernel
theorem cls_247 : classOK 494 = true := by decide +kernel
theorem cls_248 : classOK 496 = true := by decide +kernel
theorem cls_249 : classOK 498 = true := by decide +kernel
theorem cls_250 : classOK 500 = true := by decide +kernel

theorem class_241 : ∀ i, 241 ≤ i → i < 251 → classOK (2 * i) = true := by
  intro i h1 h2
  interval_cases i
  · exact cls_241
  · exact cls_242
  · exact cls_243
  · exact cls_244
  · exact cls_245
  · exact cls_246
  · exact cls_247
  · exact cls_248
  · exact cls_249
  · exact cls_250

end PolygonLines.FL
