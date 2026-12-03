import PolygonLines.ExtDefs

/-! Kernel checks of the identities on the residue classes `2i` modulo `2520`, `401 ≤ i < 411`. -/

namespace PolygonLines.FL

theorem cls_401 : classOK 802 = true := by decide +kernel
theorem cls_402 : classOK 804 = true := by decide +kernel
theorem cls_403 : classOK 806 = true := by decide +kernel
theorem cls_404 : classOK 808 = true := by decide +kernel
theorem cls_405 : classOK 810 = true := by decide +kernel
theorem cls_406 : classOK 812 = true := by decide +kernel
theorem cls_407 : classOK 814 = true := by decide +kernel
theorem cls_408 : classOK 816 = true := by decide +kernel
theorem cls_409 : classOK 818 = true := by decide +kernel
theorem cls_410 : classOK 820 = true := by decide +kernel

theorem class_401 : ∀ i, 401 ≤ i → i < 411 → classOK (2 * i) = true := by
  intro i h1 h2
  interval_cases i
  · exact cls_401
  · exact cls_402
  · exact cls_403
  · exact cls_404
  · exact cls_405
  · exact cls_406
  · exact cls_407
  · exact cls_408
  · exact cls_409
  · exact cls_410

end PolygonLines.FL
