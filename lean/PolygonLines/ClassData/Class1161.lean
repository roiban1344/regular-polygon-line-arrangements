import PolygonLines.ExtDefs

/-! Kernel checks of the identities on the residue classes `2i` modulo `2520`, `1161 ≤ i < 1171`. -/

namespace PolygonLines.FL

theorem cls_1161 : classOK 2322 = true := by decide +kernel
theorem cls_1162 : classOK 2324 = true := by decide +kernel
theorem cls_1163 : classOK 2326 = true := by decide +kernel
theorem cls_1164 : classOK 2328 = true := by decide +kernel
theorem cls_1165 : classOK 2330 = true := by decide +kernel
theorem cls_1166 : classOK 2332 = true := by decide +kernel
theorem cls_1167 : classOK 2334 = true := by decide +kernel
theorem cls_1168 : classOK 2336 = true := by decide +kernel
theorem cls_1169 : classOK 2338 = true := by decide +kernel
theorem cls_1170 : classOK 2340 = true := by decide +kernel

theorem class_1161 : ∀ i, 1161 ≤ i → i < 1171 → classOK (2 * i) = true := by
  intro i h1 h2
  interval_cases i
  · exact cls_1161
  · exact cls_1162
  · exact cls_1163
  · exact cls_1164
  · exact cls_1165
  · exact cls_1166
  · exact cls_1167
  · exact cls_1168
  · exact cls_1169
  · exact cls_1170

end PolygonLines.FL
