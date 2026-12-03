import PolygonLines.ExtDefs

/-! Kernel checks of the identities on the residue classes `2i` modulo `2520`, `1251 ≤ i < 1261`. -/

namespace PolygonLines.FL

theorem cls_1251 : classOK 2502 = true := by decide +kernel
theorem cls_1252 : classOK 2504 = true := by decide +kernel
theorem cls_1253 : classOK 2506 = true := by decide +kernel
theorem cls_1254 : classOK 2508 = true := by decide +kernel
theorem cls_1255 : classOK 2510 = true := by decide +kernel
theorem cls_1256 : classOK 2512 = true := by decide +kernel
theorem cls_1257 : classOK 2514 = true := by decide +kernel
theorem cls_1258 : classOK 2516 = true := by decide +kernel
theorem cls_1259 : classOK 2518 = true := by decide +kernel
theorem cls_1260 : classOK 2520 = true := by decide +kernel

theorem class_1251 : ∀ i, 1251 ≤ i → i < 1261 → classOK (2 * i) = true := by
  intro i h1 h2
  interval_cases i
  · exact cls_1251
  · exact cls_1252
  · exact cls_1253
  · exact cls_1254
  · exact cls_1255
  · exact cls_1256
  · exact cls_1257
  · exact cls_1258
  · exact cls_1259
  · exact cls_1260

end PolygonLines.FL
