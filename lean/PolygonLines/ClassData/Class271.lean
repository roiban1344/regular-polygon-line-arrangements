import PolygonLines.ExtDefs

/-! Kernel checks of the identities on the residue classes `2i` modulo `2520`, `271 ≤ i < 281`. -/

namespace PolygonLines.FL

theorem cls_271 : classOK 542 = true := by decide +kernel
theorem cls_272 : classOK 544 = true := by decide +kernel
theorem cls_273 : classOK 546 = true := by decide +kernel
theorem cls_274 : classOK 548 = true := by decide +kernel
theorem cls_275 : classOK 550 = true := by decide +kernel
theorem cls_276 : classOK 552 = true := by decide +kernel
theorem cls_277 : classOK 554 = true := by decide +kernel
theorem cls_278 : classOK 556 = true := by decide +kernel
theorem cls_279 : classOK 558 = true := by decide +kernel
theorem cls_280 : classOK 560 = true := by decide +kernel

theorem class_271 : ∀ i, 271 ≤ i → i < 281 → classOK (2 * i) = true := by
  intro i h1 h2
  interval_cases i
  · exact cls_271
  · exact cls_272
  · exact cls_273
  · exact cls_274
  · exact cls_275
  · exact cls_276
  · exact cls_277
  · exact cls_278
  · exact cls_279
  · exact cls_280

end PolygonLines.FL
