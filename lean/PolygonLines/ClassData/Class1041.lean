import PolygonLines.ExtDefs

/-! Kernel checks of the identities on the residue classes `2i` modulo `2520`, `1041 ≤ i < 1051`. -/

namespace PolygonLines.FL

theorem cls_1041 : classOK 2082 = true := by decide +kernel
theorem cls_1042 : classOK 2084 = true := by decide +kernel
theorem cls_1043 : classOK 2086 = true := by decide +kernel
theorem cls_1044 : classOK 2088 = true := by decide +kernel
theorem cls_1045 : classOK 2090 = true := by decide +kernel
theorem cls_1046 : classOK 2092 = true := by decide +kernel
theorem cls_1047 : classOK 2094 = true := by decide +kernel
theorem cls_1048 : classOK 2096 = true := by decide +kernel
theorem cls_1049 : classOK 2098 = true := by decide +kernel
theorem cls_1050 : classOK 2100 = true := by decide +kernel

theorem class_1041 : ∀ i, 1041 ≤ i → i < 1051 → classOK (2 * i) = true := by
  intro i h1 h2
  interval_cases i
  · exact cls_1041
  · exact cls_1042
  · exact cls_1043
  · exact cls_1044
  · exact cls_1045
  · exact cls_1046
  · exact cls_1047
  · exact cls_1048
  · exact cls_1049
  · exact cls_1050

end PolygonLines.FL
