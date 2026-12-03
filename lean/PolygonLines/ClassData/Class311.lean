import PolygonLines.ExtDefs

/-! Kernel checks of the identities on the residue classes `2i` modulo `2520`, `311 ≤ i < 321`. -/

namespace PolygonLines.FL

theorem cls_311 : classOK 622 = true := by decide +kernel
theorem cls_312 : classOK 624 = true := by decide +kernel
theorem cls_313 : classOK 626 = true := by decide +kernel
theorem cls_314 : classOK 628 = true := by decide +kernel
theorem cls_315 : classOK 630 = true := by decide +kernel
theorem cls_316 : classOK 632 = true := by decide +kernel
theorem cls_317 : classOK 634 = true := by decide +kernel
theorem cls_318 : classOK 636 = true := by decide +kernel
theorem cls_319 : classOK 638 = true := by decide +kernel
theorem cls_320 : classOK 640 = true := by decide +kernel

theorem class_311 : ∀ i, 311 ≤ i → i < 321 → classOK (2 * i) = true := by
  intro i h1 h2
  interval_cases i
  · exact cls_311
  · exact cls_312
  · exact cls_313
  · exact cls_314
  · exact cls_315
  · exact cls_316
  · exact cls_317
  · exact cls_318
  · exact cls_319
  · exact cls_320

end PolygonLines.FL
