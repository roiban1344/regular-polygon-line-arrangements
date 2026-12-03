import PolygonLines.ExtDefs

/-! Kernel checks of the identities on the residue classes `2i` modulo `2520`, `451 ≤ i < 461`. -/

namespace PolygonLines.FL

theorem cls_451 : classOK 902 = true := by decide +kernel
theorem cls_452 : classOK 904 = true := by decide +kernel
theorem cls_453 : classOK 906 = true := by decide +kernel
theorem cls_454 : classOK 908 = true := by decide +kernel
theorem cls_455 : classOK 910 = true := by decide +kernel
theorem cls_456 : classOK 912 = true := by decide +kernel
theorem cls_457 : classOK 914 = true := by decide +kernel
theorem cls_458 : classOK 916 = true := by decide +kernel
theorem cls_459 : classOK 918 = true := by decide +kernel
theorem cls_460 : classOK 920 = true := by decide +kernel

theorem class_451 : ∀ i, 451 ≤ i → i < 461 → classOK (2 * i) = true := by
  intro i h1 h2
  interval_cases i
  · exact cls_451
  · exact cls_452
  · exact cls_453
  · exact cls_454
  · exact cls_455
  · exact cls_456
  · exact cls_457
  · exact cls_458
  · exact cls_459
  · exact cls_460

end PolygonLines.FL
