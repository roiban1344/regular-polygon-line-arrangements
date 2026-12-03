import PolygonLines.ExtDefs

/-! Kernel checks of the identities on the residue classes `2i` modulo `2520`, `91 ≤ i < 101`. -/

namespace PolygonLines.FL

theorem cls_91 : classOK 182 = true := by decide +kernel
theorem cls_92 : classOK 184 = true := by decide +kernel
theorem cls_93 : classOK 186 = true := by decide +kernel
theorem cls_94 : classOK 188 = true := by decide +kernel
theorem cls_95 : classOK 190 = true := by decide +kernel
theorem cls_96 : classOK 192 = true := by decide +kernel
theorem cls_97 : classOK 194 = true := by decide +kernel
theorem cls_98 : classOK 196 = true := by decide +kernel
theorem cls_99 : classOK 198 = true := by decide +kernel
theorem cls_100 : classOK 200 = true := by decide +kernel

theorem class_91 : ∀ i, 91 ≤ i → i < 101 → classOK (2 * i) = true := by
  intro i h1 h2
  interval_cases i
  · exact cls_91
  · exact cls_92
  · exact cls_93
  · exact cls_94
  · exact cls_95
  · exact cls_96
  · exact cls_97
  · exact cls_98
  · exact cls_99
  · exact cls_100

end PolygonLines.FL
