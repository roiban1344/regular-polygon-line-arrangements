import PolygonLines.ExtDefs

/-! Kernel checks of the identities on the residue classes `2i` modulo `2520`, `211 ≤ i < 221`. -/

namespace PolygonLines.FL

theorem cls_211 : classOK 422 = true := by decide +kernel
theorem cls_212 : classOK 424 = true := by decide +kernel
theorem cls_213 : classOK 426 = true := by decide +kernel
theorem cls_214 : classOK 428 = true := by decide +kernel
theorem cls_215 : classOK 430 = true := by decide +kernel
theorem cls_216 : classOK 432 = true := by decide +kernel
theorem cls_217 : classOK 434 = true := by decide +kernel
theorem cls_218 : classOK 436 = true := by decide +kernel
theorem cls_219 : classOK 438 = true := by decide +kernel
theorem cls_220 : classOK 440 = true := by decide +kernel

theorem class_211 : ∀ i, 211 ≤ i → i < 221 → classOK (2 * i) = true := by
  intro i h1 h2
  interval_cases i
  · exact cls_211
  · exact cls_212
  · exact cls_213
  · exact cls_214
  · exact cls_215
  · exact cls_216
  · exact cls_217
  · exact cls_218
  · exact cls_219
  · exact cls_220

end PolygonLines.FL
