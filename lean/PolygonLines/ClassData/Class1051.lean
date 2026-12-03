import PolygonLines.ExtDefs

/-! Kernel checks of the identities on the residue classes `2i` modulo `2520`, `1051 ≤ i < 1061`. -/

namespace PolygonLines.FL

theorem cls_1051 : classOK 2102 = true := by decide +kernel
theorem cls_1052 : classOK 2104 = true := by decide +kernel
theorem cls_1053 : classOK 2106 = true := by decide +kernel
theorem cls_1054 : classOK 2108 = true := by decide +kernel
theorem cls_1055 : classOK 2110 = true := by decide +kernel
theorem cls_1056 : classOK 2112 = true := by decide +kernel
theorem cls_1057 : classOK 2114 = true := by decide +kernel
theorem cls_1058 : classOK 2116 = true := by decide +kernel
theorem cls_1059 : classOK 2118 = true := by decide +kernel
theorem cls_1060 : classOK 2120 = true := by decide +kernel

theorem class_1051 : ∀ i, 1051 ≤ i → i < 1061 → classOK (2 * i) = true := by
  intro i h1 h2
  interval_cases i
  · exact cls_1051
  · exact cls_1052
  · exact cls_1053
  · exact cls_1054
  · exact cls_1055
  · exact cls_1056
  · exact cls_1057
  · exact cls_1058
  · exact cls_1059
  · exact cls_1060

end PolygonLines.FL
