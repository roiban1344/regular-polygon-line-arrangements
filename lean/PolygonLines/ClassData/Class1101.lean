import PolygonLines.ExtDefs

/-! Kernel checks of the identities on the residue classes `2i` modulo `2520`, `1101 ≤ i < 1111`. -/

namespace PolygonLines.FL

theorem cls_1101 : classOK 2202 = true := by decide +kernel
theorem cls_1102 : classOK 2204 = true := by decide +kernel
theorem cls_1103 : classOK 2206 = true := by decide +kernel
theorem cls_1104 : classOK 2208 = true := by decide +kernel
theorem cls_1105 : classOK 2210 = true := by decide +kernel
theorem cls_1106 : classOK 2212 = true := by decide +kernel
theorem cls_1107 : classOK 2214 = true := by decide +kernel
theorem cls_1108 : classOK 2216 = true := by decide +kernel
theorem cls_1109 : classOK 2218 = true := by decide +kernel
theorem cls_1110 : classOK 2220 = true := by decide +kernel

theorem class_1101 : ∀ i, 1101 ≤ i → i < 1111 → classOK (2 * i) = true := by
  intro i h1 h2
  interval_cases i
  · exact cls_1101
  · exact cls_1102
  · exact cls_1103
  · exact cls_1104
  · exact cls_1105
  · exact cls_1106
  · exact cls_1107
  · exact cls_1108
  · exact cls_1109
  · exact cls_1110

end PolygonLines.FL
