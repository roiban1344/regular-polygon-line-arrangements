import PolygonLines.ExtDefs

/-! Kernel checks of the identities on the residue classes `2i` modulo `2520`, `111 ≤ i < 121`. -/

namespace PolygonLines.FL

theorem cls_111 : classOK 222 = true := by decide +kernel
theorem cls_112 : classOK 224 = true := by decide +kernel
theorem cls_113 : classOK 226 = true := by decide +kernel
theorem cls_114 : classOK 228 = true := by decide +kernel
theorem cls_115 : classOK 230 = true := by decide +kernel
theorem cls_116 : classOK 232 = true := by decide +kernel
theorem cls_117 : classOK 234 = true := by decide +kernel
theorem cls_118 : classOK 236 = true := by decide +kernel
theorem cls_119 : classOK 238 = true := by decide +kernel
theorem cls_120 : classOK 240 = true := by decide +kernel

theorem class_111 : ∀ i, 111 ≤ i → i < 121 → classOK (2 * i) = true := by
  intro i h1 h2
  interval_cases i
  · exact cls_111
  · exact cls_112
  · exact cls_113
  · exact cls_114
  · exact cls_115
  · exact cls_116
  · exact cls_117
  · exact cls_118
  · exact cls_119
  · exact cls_120

end PolygonLines.FL
