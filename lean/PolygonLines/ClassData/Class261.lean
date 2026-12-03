import PolygonLines.ExtDefs

/-! Kernel checks of the identities on the residue classes `2i` modulo `2520`, `261 ≤ i < 271`. -/

namespace PolygonLines.FL

theorem cls_261 : classOK 522 = true := by decide +kernel
theorem cls_262 : classOK 524 = true := by decide +kernel
theorem cls_263 : classOK 526 = true := by decide +kernel
theorem cls_264 : classOK 528 = true := by decide +kernel
theorem cls_265 : classOK 530 = true := by decide +kernel
theorem cls_266 : classOK 532 = true := by decide +kernel
theorem cls_267 : classOK 534 = true := by decide +kernel
theorem cls_268 : classOK 536 = true := by decide +kernel
theorem cls_269 : classOK 538 = true := by decide +kernel
theorem cls_270 : classOK 540 = true := by decide +kernel

theorem class_261 : ∀ i, 261 ≤ i → i < 271 → classOK (2 * i) = true := by
  intro i h1 h2
  interval_cases i
  · exact cls_261
  · exact cls_262
  · exact cls_263
  · exact cls_264
  · exact cls_265
  · exact cls_266
  · exact cls_267
  · exact cls_268
  · exact cls_269
  · exact cls_270

end PolygonLines.FL
