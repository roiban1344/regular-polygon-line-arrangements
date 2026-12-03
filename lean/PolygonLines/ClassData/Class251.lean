import PolygonLines.ExtDefs

/-! Kernel checks of the identities on the residue classes `2i` modulo `2520`, `251 ≤ i < 261`. -/

namespace PolygonLines.FL

theorem cls_251 : classOK 502 = true := by decide +kernel
theorem cls_252 : classOK 504 = true := by decide +kernel
theorem cls_253 : classOK 506 = true := by decide +kernel
theorem cls_254 : classOK 508 = true := by decide +kernel
theorem cls_255 : classOK 510 = true := by decide +kernel
theorem cls_256 : classOK 512 = true := by decide +kernel
theorem cls_257 : classOK 514 = true := by decide +kernel
theorem cls_258 : classOK 516 = true := by decide +kernel
theorem cls_259 : classOK 518 = true := by decide +kernel
theorem cls_260 : classOK 520 = true := by decide +kernel

theorem class_251 : ∀ i, 251 ≤ i → i < 261 → classOK (2 * i) = true := by
  intro i h1 h2
  interval_cases i
  · exact cls_251
  · exact cls_252
  · exact cls_253
  · exact cls_254
  · exact cls_255
  · exact cls_256
  · exact cls_257
  · exact cls_258
  · exact cls_259
  · exact cls_260

end PolygonLines.FL
