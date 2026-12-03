import PolygonLines.ExtDefs

/-! Kernel checks of the identities on the residue classes `2i` modulo `2520`, `131 ≤ i < 141`. -/

namespace PolygonLines.FL

theorem cls_131 : classOK 262 = true := by decide +kernel
theorem cls_132 : classOK 264 = true := by decide +kernel
theorem cls_133 : classOK 266 = true := by decide +kernel
theorem cls_134 : classOK 268 = true := by decide +kernel
theorem cls_135 : classOK 270 = true := by decide +kernel
theorem cls_136 : classOK 272 = true := by decide +kernel
theorem cls_137 : classOK 274 = true := by decide +kernel
theorem cls_138 : classOK 276 = true := by decide +kernel
theorem cls_139 : classOK 278 = true := by decide +kernel
theorem cls_140 : classOK 280 = true := by decide +kernel

theorem class_131 : ∀ i, 131 ≤ i → i < 141 → classOK (2 * i) = true := by
  intro i h1 h2
  interval_cases i
  · exact cls_131
  · exact cls_132
  · exact cls_133
  · exact cls_134
  · exact cls_135
  · exact cls_136
  · exact cls_137
  · exact cls_138
  · exact cls_139
  · exact cls_140

end PolygonLines.FL
