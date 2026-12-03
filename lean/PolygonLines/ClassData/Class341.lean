import PolygonLines.ExtDefs

/-! Kernel checks of the identities on the residue classes `2i` modulo `2520`, `341 ≤ i < 351`. -/

namespace PolygonLines.FL

theorem cls_341 : classOK 682 = true := by decide +kernel
theorem cls_342 : classOK 684 = true := by decide +kernel
theorem cls_343 : classOK 686 = true := by decide +kernel
theorem cls_344 : classOK 688 = true := by decide +kernel
theorem cls_345 : classOK 690 = true := by decide +kernel
theorem cls_346 : classOK 692 = true := by decide +kernel
theorem cls_347 : classOK 694 = true := by decide +kernel
theorem cls_348 : classOK 696 = true := by decide +kernel
theorem cls_349 : classOK 698 = true := by decide +kernel
theorem cls_350 : classOK 700 = true := by decide +kernel

theorem class_341 : ∀ i, 341 ≤ i → i < 351 → classOK (2 * i) = true := by
  intro i h1 h2
  interval_cases i
  · exact cls_341
  · exact cls_342
  · exact cls_343
  · exact cls_344
  · exact cls_345
  · exact cls_346
  · exact cls_347
  · exact cls_348
  · exact cls_349
  · exact cls_350

end PolygonLines.FL
