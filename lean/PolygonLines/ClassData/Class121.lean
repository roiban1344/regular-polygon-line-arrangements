import PolygonLines.ExtDefs

/-! Kernel checks of the identities on the residue classes `2i` modulo `2520`, `121 ≤ i < 131`. -/

namespace PolygonLines.FL

theorem cls_121 : classOK 242 = true := by decide +kernel
theorem cls_122 : classOK 244 = true := by decide +kernel
theorem cls_123 : classOK 246 = true := by decide +kernel
theorem cls_124 : classOK 248 = true := by decide +kernel
theorem cls_125 : classOK 250 = true := by decide +kernel
theorem cls_126 : classOK 252 = true := by decide +kernel
theorem cls_127 : classOK 254 = true := by decide +kernel
theorem cls_128 : classOK 256 = true := by decide +kernel
theorem cls_129 : classOK 258 = true := by decide +kernel
theorem cls_130 : classOK 260 = true := by decide +kernel

theorem class_121 : ∀ i, 121 ≤ i → i < 131 → classOK (2 * i) = true := by
  intro i h1 h2
  interval_cases i
  · exact cls_121
  · exact cls_122
  · exact cls_123
  · exact cls_124
  · exact cls_125
  · exact cls_126
  · exact cls_127
  · exact cls_128
  · exact cls_129
  · exact cls_130

end PolygonLines.FL
