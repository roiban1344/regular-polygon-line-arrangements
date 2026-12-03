import PolygonLines.ExtDefs

/-! Kernel checks of the identities on the residue classes `2i` modulo `2520`, `521 ≤ i < 531`. -/

namespace PolygonLines.FL

theorem cls_521 : classOK 1042 = true := by decide +kernel
theorem cls_522 : classOK 1044 = true := by decide +kernel
theorem cls_523 : classOK 1046 = true := by decide +kernel
theorem cls_524 : classOK 1048 = true := by decide +kernel
theorem cls_525 : classOK 1050 = true := by decide +kernel
theorem cls_526 : classOK 1052 = true := by decide +kernel
theorem cls_527 : classOK 1054 = true := by decide +kernel
theorem cls_528 : classOK 1056 = true := by decide +kernel
theorem cls_529 : classOK 1058 = true := by decide +kernel
theorem cls_530 : classOK 1060 = true := by decide +kernel

theorem class_521 : ∀ i, 521 ≤ i → i < 531 → classOK (2 * i) = true := by
  intro i h1 h2
  interval_cases i
  · exact cls_521
  · exact cls_522
  · exact cls_523
  · exact cls_524
  · exact cls_525
  · exact cls_526
  · exact cls_527
  · exact cls_528
  · exact cls_529
  · exact cls_530

end PolygonLines.FL
