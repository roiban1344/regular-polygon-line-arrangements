import PolygonLines.ExtDefs

/-! Kernel checks of the identities on the residue classes `2i` modulo `2520`, `101 ≤ i < 111`. -/

namespace PolygonLines.FL

theorem cls_101 : classOK 202 = true := by decide +kernel
theorem cls_102 : classOK 204 = true := by decide +kernel
theorem cls_103 : classOK 206 = true := by decide +kernel
theorem cls_104 : classOK 208 = true := by decide +kernel
theorem cls_105 : classOK 210 = true := by decide +kernel
theorem cls_106 : classOK 212 = true := by decide +kernel
theorem cls_107 : classOK 214 = true := by decide +kernel
theorem cls_108 : classOK 216 = true := by decide +kernel
theorem cls_109 : classOK 218 = true := by decide +kernel
theorem cls_110 : classOK 220 = true := by decide +kernel

theorem class_101 : ∀ i, 101 ≤ i → i < 111 → classOK (2 * i) = true := by
  intro i h1 h2
  interval_cases i
  · exact cls_101
  · exact cls_102
  · exact cls_103
  · exact cls_104
  · exact cls_105
  · exact cls_106
  · exact cls_107
  · exact cls_108
  · exact cls_109
  · exact cls_110

end PolygonLines.FL
