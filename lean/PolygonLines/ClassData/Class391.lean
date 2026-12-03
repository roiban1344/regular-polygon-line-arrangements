import PolygonLines.ExtDefs

/-! Kernel checks of the identities on the residue classes `2i` modulo `2520`, `391 ≤ i < 401`. -/

namespace PolygonLines.FL

theorem cls_391 : classOK 782 = true := by decide +kernel
theorem cls_392 : classOK 784 = true := by decide +kernel
theorem cls_393 : classOK 786 = true := by decide +kernel
theorem cls_394 : classOK 788 = true := by decide +kernel
theorem cls_395 : classOK 790 = true := by decide +kernel
theorem cls_396 : classOK 792 = true := by decide +kernel
theorem cls_397 : classOK 794 = true := by decide +kernel
theorem cls_398 : classOK 796 = true := by decide +kernel
theorem cls_399 : classOK 798 = true := by decide +kernel
theorem cls_400 : classOK 800 = true := by decide +kernel

theorem class_391 : ∀ i, 391 ≤ i → i < 401 → classOK (2 * i) = true := by
  intro i h1 h2
  interval_cases i
  · exact cls_391
  · exact cls_392
  · exact cls_393
  · exact cls_394
  · exact cls_395
  · exact cls_396
  · exact cls_397
  · exact cls_398
  · exact cls_399
  · exact cls_400

end PolygonLines.FL
