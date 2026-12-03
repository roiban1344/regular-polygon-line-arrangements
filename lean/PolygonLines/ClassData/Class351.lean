import PolygonLines.ExtDefs

/-! Kernel checks of the identities on the residue classes `2i` modulo `2520`, `351 ≤ i < 361`. -/

namespace PolygonLines.FL

theorem cls_351 : classOK 702 = true := by decide +kernel
theorem cls_352 : classOK 704 = true := by decide +kernel
theorem cls_353 : classOK 706 = true := by decide +kernel
theorem cls_354 : classOK 708 = true := by decide +kernel
theorem cls_355 : classOK 710 = true := by decide +kernel
theorem cls_356 : classOK 712 = true := by decide +kernel
theorem cls_357 : classOK 714 = true := by decide +kernel
theorem cls_358 : classOK 716 = true := by decide +kernel
theorem cls_359 : classOK 718 = true := by decide +kernel
theorem cls_360 : classOK 720 = true := by decide +kernel

theorem class_351 : ∀ i, 351 ≤ i → i < 361 → classOK (2 * i) = true := by
  intro i h1 h2
  interval_cases i
  · exact cls_351
  · exact cls_352
  · exact cls_353
  · exact cls_354
  · exact cls_355
  · exact cls_356
  · exact cls_357
  · exact cls_358
  · exact cls_359
  · exact cls_360

end PolygonLines.FL
