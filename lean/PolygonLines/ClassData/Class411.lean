import PolygonLines.ExtDefs

/-! Kernel checks of the identities on the residue classes `2i` modulo `2520`, `411 ≤ i < 421`. -/

namespace PolygonLines.FL

theorem cls_411 : classOK 822 = true := by decide +kernel
theorem cls_412 : classOK 824 = true := by decide +kernel
theorem cls_413 : classOK 826 = true := by decide +kernel
theorem cls_414 : classOK 828 = true := by decide +kernel
theorem cls_415 : classOK 830 = true := by decide +kernel
theorem cls_416 : classOK 832 = true := by decide +kernel
theorem cls_417 : classOK 834 = true := by decide +kernel
theorem cls_418 : classOK 836 = true := by decide +kernel
theorem cls_419 : classOK 838 = true := by decide +kernel
theorem cls_420 : classOK 840 = true := by decide +kernel

theorem class_411 : ∀ i, 411 ≤ i → i < 421 → classOK (2 * i) = true := by
  intro i h1 h2
  interval_cases i
  · exact cls_411
  · exact cls_412
  · exact cls_413
  · exact cls_414
  · exact cls_415
  · exact cls_416
  · exact cls_417
  · exact cls_418
  · exact cls_419
  · exact cls_420

end PolygonLines.FL
