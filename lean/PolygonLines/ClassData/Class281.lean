import PolygonLines.ExtDefs

/-! Kernel checks of the identities on the residue classes `2i` modulo `2520`, `281 ≤ i < 291`. -/

namespace PolygonLines.FL

theorem cls_281 : classOK 562 = true := by decide +kernel
theorem cls_282 : classOK 564 = true := by decide +kernel
theorem cls_283 : classOK 566 = true := by decide +kernel
theorem cls_284 : classOK 568 = true := by decide +kernel
theorem cls_285 : classOK 570 = true := by decide +kernel
theorem cls_286 : classOK 572 = true := by decide +kernel
theorem cls_287 : classOK 574 = true := by decide +kernel
theorem cls_288 : classOK 576 = true := by decide +kernel
theorem cls_289 : classOK 578 = true := by decide +kernel
theorem cls_290 : classOK 580 = true := by decide +kernel

theorem class_281 : ∀ i, 281 ≤ i → i < 291 → classOK (2 * i) = true := by
  intro i h1 h2
  interval_cases i
  · exact cls_281
  · exact cls_282
  · exact cls_283
  · exact cls_284
  · exact cls_285
  · exact cls_286
  · exact cls_287
  · exact cls_288
  · exact cls_289
  · exact cls_290

end PolygonLines.FL
