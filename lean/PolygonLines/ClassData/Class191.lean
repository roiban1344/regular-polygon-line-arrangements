import PolygonLines.ExtDefs

/-! Kernel checks of the identities on the residue classes `2i` modulo `2520`, `191 ≤ i < 201`. -/

namespace PolygonLines.FL

theorem cls_191 : classOK 382 = true := by decide +kernel
theorem cls_192 : classOK 384 = true := by decide +kernel
theorem cls_193 : classOK 386 = true := by decide +kernel
theorem cls_194 : classOK 388 = true := by decide +kernel
theorem cls_195 : classOK 390 = true := by decide +kernel
theorem cls_196 : classOK 392 = true := by decide +kernel
theorem cls_197 : classOK 394 = true := by decide +kernel
theorem cls_198 : classOK 396 = true := by decide +kernel
theorem cls_199 : classOK 398 = true := by decide +kernel
theorem cls_200 : classOK 400 = true := by decide +kernel

theorem class_191 : ∀ i, 191 ≤ i → i < 201 → classOK (2 * i) = true := by
  intro i h1 h2
  interval_cases i
  · exact cls_191
  · exact cls_192
  · exact cls_193
  · exact cls_194
  · exact cls_195
  · exact cls_196
  · exact cls_197
  · exact cls_198
  · exact cls_199
  · exact cls_200

end PolygonLines.FL
