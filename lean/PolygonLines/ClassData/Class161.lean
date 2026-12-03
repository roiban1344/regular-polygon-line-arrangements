import PolygonLines.ExtDefs

/-! Kernel checks of the identities on the residue classes `2i` modulo `2520`, `161 ≤ i < 171`. -/

namespace PolygonLines.FL

theorem cls_161 : classOK 322 = true := by decide +kernel
theorem cls_162 : classOK 324 = true := by decide +kernel
theorem cls_163 : classOK 326 = true := by decide +kernel
theorem cls_164 : classOK 328 = true := by decide +kernel
theorem cls_165 : classOK 330 = true := by decide +kernel
theorem cls_166 : classOK 332 = true := by decide +kernel
theorem cls_167 : classOK 334 = true := by decide +kernel
theorem cls_168 : classOK 336 = true := by decide +kernel
theorem cls_169 : classOK 338 = true := by decide +kernel
theorem cls_170 : classOK 340 = true := by decide +kernel

theorem class_161 : ∀ i, 161 ≤ i → i < 171 → classOK (2 * i) = true := by
  intro i h1 h2
  interval_cases i
  · exact cls_161
  · exact cls_162
  · exact cls_163
  · exact cls_164
  · exact cls_165
  · exact cls_166
  · exact cls_167
  · exact cls_168
  · exact cls_169
  · exact cls_170

end PolygonLines.FL
