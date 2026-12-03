import PolygonLines.ExtDefs

/-! Kernel checks of the identities on the residue classes `2i` modulo `2520`, `371 ≤ i < 381`. -/

namespace PolygonLines.FL

theorem cls_371 : classOK 742 = true := by decide +kernel
theorem cls_372 : classOK 744 = true := by decide +kernel
theorem cls_373 : classOK 746 = true := by decide +kernel
theorem cls_374 : classOK 748 = true := by decide +kernel
theorem cls_375 : classOK 750 = true := by decide +kernel
theorem cls_376 : classOK 752 = true := by decide +kernel
theorem cls_377 : classOK 754 = true := by decide +kernel
theorem cls_378 : classOK 756 = true := by decide +kernel
theorem cls_379 : classOK 758 = true := by decide +kernel
theorem cls_380 : classOK 760 = true := by decide +kernel

theorem class_371 : ∀ i, 371 ≤ i → i < 381 → classOK (2 * i) = true := by
  intro i h1 h2
  interval_cases i
  · exact cls_371
  · exact cls_372
  · exact cls_373
  · exact cls_374
  · exact cls_375
  · exact cls_376
  · exact cls_377
  · exact cls_378
  · exact cls_379
  · exact cls_380

end PolygonLines.FL
