import PolygonLines.ExtDefs

/-! Kernel checks of the identities on the residue classes `2i` modulo `2520`, `221 ≤ i < 231`. -/

namespace PolygonLines.FL

theorem cls_221 : classOK 442 = true := by decide +kernel
theorem cls_222 : classOK 444 = true := by decide +kernel
theorem cls_223 : classOK 446 = true := by decide +kernel
theorem cls_224 : classOK 448 = true := by decide +kernel
theorem cls_225 : classOK 450 = true := by decide +kernel
theorem cls_226 : classOK 452 = true := by decide +kernel
theorem cls_227 : classOK 454 = true := by decide +kernel
theorem cls_228 : classOK 456 = true := by decide +kernel
theorem cls_229 : classOK 458 = true := by decide +kernel
theorem cls_230 : classOK 460 = true := by decide +kernel

theorem class_221 : ∀ i, 221 ≤ i → i < 231 → classOK (2 * i) = true := by
  intro i h1 h2
  interval_cases i
  · exact cls_221
  · exact cls_222
  · exact cls_223
  · exact cls_224
  · exact cls_225
  · exact cls_226
  · exact cls_227
  · exact cls_228
  · exact cls_229
  · exact cls_230

end PolygonLines.FL
