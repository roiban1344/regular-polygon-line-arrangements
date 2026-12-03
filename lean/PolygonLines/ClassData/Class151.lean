import PolygonLines.ExtDefs

/-! Kernel checks of the identities on the residue classes `2i` modulo `2520`, `151 ≤ i < 161`. -/

namespace PolygonLines.FL

theorem cls_151 : classOK 302 = true := by decide +kernel
theorem cls_152 : classOK 304 = true := by decide +kernel
theorem cls_153 : classOK 306 = true := by decide +kernel
theorem cls_154 : classOK 308 = true := by decide +kernel
theorem cls_155 : classOK 310 = true := by decide +kernel
theorem cls_156 : classOK 312 = true := by decide +kernel
theorem cls_157 : classOK 314 = true := by decide +kernel
theorem cls_158 : classOK 316 = true := by decide +kernel
theorem cls_159 : classOK 318 = true := by decide +kernel
theorem cls_160 : classOK 320 = true := by decide +kernel

theorem class_151 : ∀ i, 151 ≤ i → i < 161 → classOK (2 * i) = true := by
  intro i h1 h2
  interval_cases i
  · exact cls_151
  · exact cls_152
  · exact cls_153
  · exact cls_154
  · exact cls_155
  · exact cls_156
  · exact cls_157
  · exact cls_158
  · exact cls_159
  · exact cls_160

end PolygonLines.FL
