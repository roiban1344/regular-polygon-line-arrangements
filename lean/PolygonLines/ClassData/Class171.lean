import PolygonLines.ExtDefs

/-! Kernel checks of the identities on the residue classes `2i` modulo `2520`, `171 ≤ i < 181`. -/

namespace PolygonLines.FL

theorem cls_171 : classOK 342 = true := by decide +kernel
theorem cls_172 : classOK 344 = true := by decide +kernel
theorem cls_173 : classOK 346 = true := by decide +kernel
theorem cls_174 : classOK 348 = true := by decide +kernel
theorem cls_175 : classOK 350 = true := by decide +kernel
theorem cls_176 : classOK 352 = true := by decide +kernel
theorem cls_177 : classOK 354 = true := by decide +kernel
theorem cls_178 : classOK 356 = true := by decide +kernel
theorem cls_179 : classOK 358 = true := by decide +kernel
theorem cls_180 : classOK 360 = true := by decide +kernel

theorem class_171 : ∀ i, 171 ≤ i → i < 181 → classOK (2 * i) = true := by
  intro i h1 h2
  interval_cases i
  · exact cls_171
  · exact cls_172
  · exact cls_173
  · exact cls_174
  · exact cls_175
  · exact cls_176
  · exact cls_177
  · exact cls_178
  · exact cls_179
  · exact cls_180

end PolygonLines.FL
