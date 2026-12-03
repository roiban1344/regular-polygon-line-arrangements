import PolygonLines.ExtDefs

/-! Kernel checks of the identities on the residue classes `2i` modulo `2520`, `141 ≤ i < 151`. -/

namespace PolygonLines.FL

theorem cls_141 : classOK 282 = true := by decide +kernel
theorem cls_142 : classOK 284 = true := by decide +kernel
theorem cls_143 : classOK 286 = true := by decide +kernel
theorem cls_144 : classOK 288 = true := by decide +kernel
theorem cls_145 : classOK 290 = true := by decide +kernel
theorem cls_146 : classOK 292 = true := by decide +kernel
theorem cls_147 : classOK 294 = true := by decide +kernel
theorem cls_148 : classOK 296 = true := by decide +kernel
theorem cls_149 : classOK 298 = true := by decide +kernel
theorem cls_150 : classOK 300 = true := by decide +kernel

theorem class_141 : ∀ i, 141 ≤ i → i < 151 → classOK (2 * i) = true := by
  intro i h1 h2
  interval_cases i
  · exact cls_141
  · exact cls_142
  · exact cls_143
  · exact cls_144
  · exact cls_145
  · exact cls_146
  · exact cls_147
  · exact cls_148
  · exact cls_149
  · exact cls_150

end PolygonLines.FL
