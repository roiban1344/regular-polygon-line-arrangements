import PolygonLines.ExtDefs

/-! Kernel checks of the identities on the residue classes `2i` modulo `2520`, `461 ≤ i < 471`. -/

namespace PolygonLines.FL

theorem cls_461 : classOK 922 = true := by decide +kernel
theorem cls_462 : classOK 924 = true := by decide +kernel
theorem cls_463 : classOK 926 = true := by decide +kernel
theorem cls_464 : classOK 928 = true := by decide +kernel
theorem cls_465 : classOK 930 = true := by decide +kernel
theorem cls_466 : classOK 932 = true := by decide +kernel
theorem cls_467 : classOK 934 = true := by decide +kernel
theorem cls_468 : classOK 936 = true := by decide +kernel
theorem cls_469 : classOK 938 = true := by decide +kernel
theorem cls_470 : classOK 940 = true := by decide +kernel

theorem class_461 : ∀ i, 461 ≤ i → i < 471 → classOK (2 * i) = true := by
  intro i h1 h2
  interval_cases i
  · exact cls_461
  · exact cls_462
  · exact cls_463
  · exact cls_464
  · exact cls_465
  · exact cls_466
  · exact cls_467
  · exact cls_468
  · exact cls_469
  · exact cls_470

end PolygonLines.FL
