import PolygonLines.ExtDefs

/-! Kernel checks of the identities on the residue classes `2i` modulo `2520`, `361 ≤ i < 371`. -/

namespace PolygonLines.FL

theorem cls_361 : classOK 722 = true := by decide +kernel
theorem cls_362 : classOK 724 = true := by decide +kernel
theorem cls_363 : classOK 726 = true := by decide +kernel
theorem cls_364 : classOK 728 = true := by decide +kernel
theorem cls_365 : classOK 730 = true := by decide +kernel
theorem cls_366 : classOK 732 = true := by decide +kernel
theorem cls_367 : classOK 734 = true := by decide +kernel
theorem cls_368 : classOK 736 = true := by decide +kernel
theorem cls_369 : classOK 738 = true := by decide +kernel
theorem cls_370 : classOK 740 = true := by decide +kernel

theorem class_361 : ∀ i, 361 ≤ i → i < 371 → classOK (2 * i) = true := by
  intro i h1 h2
  interval_cases i
  · exact cls_361
  · exact cls_362
  · exact cls_363
  · exact cls_364
  · exact cls_365
  · exact cls_366
  · exact cls_367
  · exact cls_368
  · exact cls_369
  · exact cls_370

end PolygonLines.FL
