import PolygonLines.ExtDefs

/-! Kernel checks of the identities on the residue classes `2i` modulo `2520`, `201 ≤ i < 211`. -/

namespace PolygonLines.FL

theorem cls_201 : classOK 402 = true := by decide +kernel
theorem cls_202 : classOK 404 = true := by decide +kernel
theorem cls_203 : classOK 406 = true := by decide +kernel
theorem cls_204 : classOK 408 = true := by decide +kernel
theorem cls_205 : classOK 410 = true := by decide +kernel
theorem cls_206 : classOK 412 = true := by decide +kernel
theorem cls_207 : classOK 414 = true := by decide +kernel
theorem cls_208 : classOK 416 = true := by decide +kernel
theorem cls_209 : classOK 418 = true := by decide +kernel
theorem cls_210 : classOK 420 = true := by decide +kernel

theorem class_201 : ∀ i, 201 ≤ i → i < 211 → classOK (2 * i) = true := by
  intro i h1 h2
  interval_cases i
  · exact cls_201
  · exact cls_202
  · exact cls_203
  · exact cls_204
  · exact cls_205
  · exact cls_206
  · exact cls_207
  · exact cls_208
  · exact cls_209
  · exact cls_210

end PolygonLines.FL
