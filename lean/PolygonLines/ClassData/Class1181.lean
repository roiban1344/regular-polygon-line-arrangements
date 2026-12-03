import PolygonLines.ExtDefs

/-! Kernel checks of the identities on the residue classes `2i` modulo `2520`, `1181 ≤ i < 1191`. -/

namespace PolygonLines.FL

theorem cls_1181 : classOK 2362 = true := by decide +kernel
theorem cls_1182 : classOK 2364 = true := by decide +kernel
theorem cls_1183 : classOK 2366 = true := by decide +kernel
theorem cls_1184 : classOK 2368 = true := by decide +kernel
theorem cls_1185 : classOK 2370 = true := by decide +kernel
theorem cls_1186 : classOK 2372 = true := by decide +kernel
theorem cls_1187 : classOK 2374 = true := by decide +kernel
theorem cls_1188 : classOK 2376 = true := by decide +kernel
theorem cls_1189 : classOK 2378 = true := by decide +kernel
theorem cls_1190 : classOK 2380 = true := by decide +kernel

theorem class_1181 : ∀ i, 1181 ≤ i → i < 1191 → classOK (2 * i) = true := by
  intro i h1 h2
  interval_cases i
  · exact cls_1181
  · exact cls_1182
  · exact cls_1183
  · exact cls_1184
  · exact cls_1185
  · exact cls_1186
  · exact cls_1187
  · exact cls_1188
  · exact cls_1189
  · exact cls_1190

end PolygonLines.FL
