import PolygonLines.ExtDefs

/-! Kernel checks of the identities on the residue classes `2i` modulo `2520`, `231 ≤ i < 241`. -/

namespace PolygonLines.FL

theorem cls_231 : classOK 462 = true := by decide +kernel
theorem cls_232 : classOK 464 = true := by decide +kernel
theorem cls_233 : classOK 466 = true := by decide +kernel
theorem cls_234 : classOK 468 = true := by decide +kernel
theorem cls_235 : classOK 470 = true := by decide +kernel
theorem cls_236 : classOK 472 = true := by decide +kernel
theorem cls_237 : classOK 474 = true := by decide +kernel
theorem cls_238 : classOK 476 = true := by decide +kernel
theorem cls_239 : classOK 478 = true := by decide +kernel
theorem cls_240 : classOK 480 = true := by decide +kernel

theorem class_231 : ∀ i, 231 ≤ i → i < 241 → classOK (2 * i) = true := by
  intro i h1 h2
  interval_cases i
  · exact cls_231
  · exact cls_232
  · exact cls_233
  · exact cls_234
  · exact cls_235
  · exact cls_236
  · exact cls_237
  · exact cls_238
  · exact cls_239
  · exact cls_240

end PolygonLines.FL
