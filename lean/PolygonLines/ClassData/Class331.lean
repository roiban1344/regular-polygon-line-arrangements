import PolygonLines.ExtDefs

/-! Kernel checks of the identities on the residue classes `2i` modulo `2520`, `331 ≤ i < 341`. -/

namespace PolygonLines.FL

theorem cls_331 : classOK 662 = true := by decide +kernel
theorem cls_332 : classOK 664 = true := by decide +kernel
theorem cls_333 : classOK 666 = true := by decide +kernel
theorem cls_334 : classOK 668 = true := by decide +kernel
theorem cls_335 : classOK 670 = true := by decide +kernel
theorem cls_336 : classOK 672 = true := by decide +kernel
theorem cls_337 : classOK 674 = true := by decide +kernel
theorem cls_338 : classOK 676 = true := by decide +kernel
theorem cls_339 : classOK 678 = true := by decide +kernel
theorem cls_340 : classOK 680 = true := by decide +kernel

theorem class_331 : ∀ i, 331 ≤ i → i < 341 → classOK (2 * i) = true := by
  intro i h1 h2
  interval_cases i
  · exact cls_331
  · exact cls_332
  · exact cls_333
  · exact cls_334
  · exact cls_335
  · exact cls_336
  · exact cls_337
  · exact cls_338
  · exact cls_339
  · exact cls_340

end PolygonLines.FL
