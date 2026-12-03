import PolygonLines.ExtDefs

/-! Kernel checks of the identities on the residue classes `2i` modulo `2520`, `491 ≤ i < 501`. -/

namespace PolygonLines.FL

theorem cls_491 : classOK 982 = true := by decide +kernel
theorem cls_492 : classOK 984 = true := by decide +kernel
theorem cls_493 : classOK 986 = true := by decide +kernel
theorem cls_494 : classOK 988 = true := by decide +kernel
theorem cls_495 : classOK 990 = true := by decide +kernel
theorem cls_496 : classOK 992 = true := by decide +kernel
theorem cls_497 : classOK 994 = true := by decide +kernel
theorem cls_498 : classOK 996 = true := by decide +kernel
theorem cls_499 : classOK 998 = true := by decide +kernel
theorem cls_500 : classOK 1000 = true := by decide +kernel

theorem class_491 : ∀ i, 491 ≤ i → i < 501 → classOK (2 * i) = true := by
  intro i h1 h2
  interval_cases i
  · exact cls_491
  · exact cls_492
  · exact cls_493
  · exact cls_494
  · exact cls_495
  · exact cls_496
  · exact cls_497
  · exact cls_498
  · exact cls_499
  · exact cls_500

end PolygonLines.FL
