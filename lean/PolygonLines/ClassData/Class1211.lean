import PolygonLines.ExtDefs

/-! Kernel checks of the identities on the residue classes `2i` modulo `2520`, `1211 ≤ i < 1221`. -/

namespace PolygonLines.FL

theorem cls_1211 : classOK 2422 = true := by decide +kernel
theorem cls_1212 : classOK 2424 = true := by decide +kernel
theorem cls_1213 : classOK 2426 = true := by decide +kernel
theorem cls_1214 : classOK 2428 = true := by decide +kernel
theorem cls_1215 : classOK 2430 = true := by decide +kernel
theorem cls_1216 : classOK 2432 = true := by decide +kernel
theorem cls_1217 : classOK 2434 = true := by decide +kernel
theorem cls_1218 : classOK 2436 = true := by decide +kernel
theorem cls_1219 : classOK 2438 = true := by decide +kernel
theorem cls_1220 : classOK 2440 = true := by decide +kernel

theorem class_1211 : ∀ i, 1211 ≤ i → i < 1221 → classOK (2 * i) = true := by
  intro i h1 h2
  interval_cases i
  · exact cls_1211
  · exact cls_1212
  · exact cls_1213
  · exact cls_1214
  · exact cls_1215
  · exact cls_1216
  · exact cls_1217
  · exact cls_1218
  · exact cls_1219
  · exact cls_1220

end PolygonLines.FL
