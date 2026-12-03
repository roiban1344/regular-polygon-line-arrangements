import PolygonLines.ExtDefs

/-! Kernel checks of the identities on the residue classes `2i` modulo `2520`, `1081 ≤ i < 1091`. -/

namespace PolygonLines.FL

theorem cls_1081 : classOK 2162 = true := by decide +kernel
theorem cls_1082 : classOK 2164 = true := by decide +kernel
theorem cls_1083 : classOK 2166 = true := by decide +kernel
theorem cls_1084 : classOK 2168 = true := by decide +kernel
theorem cls_1085 : classOK 2170 = true := by decide +kernel
theorem cls_1086 : classOK 2172 = true := by decide +kernel
theorem cls_1087 : classOK 2174 = true := by decide +kernel
theorem cls_1088 : classOK 2176 = true := by decide +kernel
theorem cls_1089 : classOK 2178 = true := by decide +kernel
theorem cls_1090 : classOK 2180 = true := by decide +kernel

theorem class_1081 : ∀ i, 1081 ≤ i → i < 1091 → classOK (2 * i) = true := by
  intro i h1 h2
  interval_cases i
  · exact cls_1081
  · exact cls_1082
  · exact cls_1083
  · exact cls_1084
  · exact cls_1085
  · exact cls_1086
  · exact cls_1087
  · exact cls_1088
  · exact cls_1089
  · exact cls_1090

end PolygonLines.FL
