import PolygonLines.ExtDefs

/-! Kernel checks of the identities on the residue classes `2i` modulo `2520`, `471 ≤ i < 481`. -/

namespace PolygonLines.FL

theorem cls_471 : classOK 942 = true := by decide +kernel
theorem cls_472 : classOK 944 = true := by decide +kernel
theorem cls_473 : classOK 946 = true := by decide +kernel
theorem cls_474 : classOK 948 = true := by decide +kernel
theorem cls_475 : classOK 950 = true := by decide +kernel
theorem cls_476 : classOK 952 = true := by decide +kernel
theorem cls_477 : classOK 954 = true := by decide +kernel
theorem cls_478 : classOK 956 = true := by decide +kernel
theorem cls_479 : classOK 958 = true := by decide +kernel
theorem cls_480 : classOK 960 = true := by decide +kernel

theorem class_471 : ∀ i, 471 ≤ i → i < 481 → classOK (2 * i) = true := by
  intro i h1 h2
  interval_cases i
  · exact cls_471
  · exact cls_472
  · exact cls_473
  · exact cls_474
  · exact cls_475
  · exact cls_476
  · exact cls_477
  · exact cls_478
  · exact cls_479
  · exact cls_480

end PolygonLines.FL
