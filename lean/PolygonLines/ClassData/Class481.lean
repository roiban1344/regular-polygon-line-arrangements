import PolygonLines.ExtDefs

/-! Kernel checks of the identities on the residue classes `2i` modulo `2520`, `481 ≤ i < 491`. -/

namespace PolygonLines.FL

theorem cls_481 : classOK 962 = true := by decide +kernel
theorem cls_482 : classOK 964 = true := by decide +kernel
theorem cls_483 : classOK 966 = true := by decide +kernel
theorem cls_484 : classOK 968 = true := by decide +kernel
theorem cls_485 : classOK 970 = true := by decide +kernel
theorem cls_486 : classOK 972 = true := by decide +kernel
theorem cls_487 : classOK 974 = true := by decide +kernel
theorem cls_488 : classOK 976 = true := by decide +kernel
theorem cls_489 : classOK 978 = true := by decide +kernel
theorem cls_490 : classOK 980 = true := by decide +kernel

theorem class_481 : ∀ i, 481 ≤ i → i < 491 → classOK (2 * i) = true := by
  intro i h1 h2
  interval_cases i
  · exact cls_481
  · exact cls_482
  · exact cls_483
  · exact cls_484
  · exact cls_485
  · exact cls_486
  · exact cls_487
  · exact cls_488
  · exact cls_489
  · exact cls_490

end PolygonLines.FL
