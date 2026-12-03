import PolygonLines.ExtDefs

/-! Kernel checks of the identities on the residue classes `2i` modulo `2520`, `181 ≤ i < 191`. -/

namespace PolygonLines.FL

theorem cls_181 : classOK 362 = true := by decide +kernel
theorem cls_182 : classOK 364 = true := by decide +kernel
theorem cls_183 : classOK 366 = true := by decide +kernel
theorem cls_184 : classOK 368 = true := by decide +kernel
theorem cls_185 : classOK 370 = true := by decide +kernel
theorem cls_186 : classOK 372 = true := by decide +kernel
theorem cls_187 : classOK 374 = true := by decide +kernel
theorem cls_188 : classOK 376 = true := by decide +kernel
theorem cls_189 : classOK 378 = true := by decide +kernel
theorem cls_190 : classOK 380 = true := by decide +kernel

theorem class_181 : ∀ i, 181 ≤ i → i < 191 → classOK (2 * i) = true := by
  intro i h1 h2
  interval_cases i
  · exact cls_181
  · exact cls_182
  · exact cls_183
  · exact cls_184
  · exact cls_185
  · exact cls_186
  · exact cls_187
  · exact cls_188
  · exact cls_189
  · exact cls_190

end PolygonLines.FL
