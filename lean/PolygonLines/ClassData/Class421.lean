import PolygonLines.ExtDefs

/-! Kernel checks of the identities on the residue classes `2i` modulo `2520`, `421 ≤ i < 431`. -/

namespace PolygonLines.FL

theorem cls_421 : classOK 842 = true := by decide +kernel
theorem cls_422 : classOK 844 = true := by decide +kernel
theorem cls_423 : classOK 846 = true := by decide +kernel
theorem cls_424 : classOK 848 = true := by decide +kernel
theorem cls_425 : classOK 850 = true := by decide +kernel
theorem cls_426 : classOK 852 = true := by decide +kernel
theorem cls_427 : classOK 854 = true := by decide +kernel
theorem cls_428 : classOK 856 = true := by decide +kernel
theorem cls_429 : classOK 858 = true := by decide +kernel
theorem cls_430 : classOK 860 = true := by decide +kernel

theorem class_421 : ∀ i, 421 ≤ i → i < 431 → classOK (2 * i) = true := by
  intro i h1 h2
  interval_cases i
  · exact cls_421
  · exact cls_422
  · exact cls_423
  · exact cls_424
  · exact cls_425
  · exact cls_426
  · exact cls_427
  · exact cls_428
  · exact cls_429
  · exact cls_430

end PolygonLines.FL
