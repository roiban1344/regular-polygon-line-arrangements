import PolygonLines.ExtDefs

/-! Kernel checks of the identities on the residue classes `2i` modulo `2520`, `71 ≤ i < 81`. -/

namespace PolygonLines.FL

theorem cls_71 : classOK 142 = true := by decide +kernel
theorem cls_72 : classOK 144 = true := by decide +kernel
theorem cls_73 : classOK 146 = true := by decide +kernel
theorem cls_74 : classOK 148 = true := by decide +kernel
theorem cls_75 : classOK 150 = true := by decide +kernel
theorem cls_76 : classOK 152 = true := by decide +kernel
theorem cls_77 : classOK 154 = true := by decide +kernel
theorem cls_78 : classOK 156 = true := by decide +kernel
theorem cls_79 : classOK 158 = true := by decide +kernel
theorem cls_80 : classOK 160 = true := by decide +kernel

theorem class_71 : ∀ i, 71 ≤ i → i < 81 → classOK (2 * i) = true := by
  intro i h1 h2
  interval_cases i
  · exact cls_71
  · exact cls_72
  · exact cls_73
  · exact cls_74
  · exact cls_75
  · exact cls_76
  · exact cls_77
  · exact cls_78
  · exact cls_79
  · exact cls_80

end PolygonLines.FL
