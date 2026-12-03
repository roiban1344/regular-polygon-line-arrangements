import PolygonLines.ExtDefs

/-! Kernel checks of the identities on the residue classes `2i` modulo `2520`, `1201 ≤ i < 1211`. -/

namespace PolygonLines.FL

theorem cls_1201 : classOK 2402 = true := by decide +kernel
theorem cls_1202 : classOK 2404 = true := by decide +kernel
theorem cls_1203 : classOK 2406 = true := by decide +kernel
theorem cls_1204 : classOK 2408 = true := by decide +kernel
theorem cls_1205 : classOK 2410 = true := by decide +kernel
theorem cls_1206 : classOK 2412 = true := by decide +kernel
theorem cls_1207 : classOK 2414 = true := by decide +kernel
theorem cls_1208 : classOK 2416 = true := by decide +kernel
theorem cls_1209 : classOK 2418 = true := by decide +kernel
theorem cls_1210 : classOK 2420 = true := by decide +kernel

theorem class_1201 : ∀ i, 1201 ≤ i → i < 1211 → classOK (2 * i) = true := by
  intro i h1 h2
  interval_cases i
  · exact cls_1201
  · exact cls_1202
  · exact cls_1203
  · exact cls_1204
  · exact cls_1205
  · exact cls_1206
  · exact cls_1207
  · exact cls_1208
  · exact cls_1209
  · exact cls_1210

end PolygonLines.FL
