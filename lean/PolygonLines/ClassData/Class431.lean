import PolygonLines.ExtDefs

/-! Kernel checks of the identities on the residue classes `2i` modulo `2520`, `431 ≤ i < 441`. -/

namespace PolygonLines.FL

theorem cls_431 : classOK 862 = true := by decide +kernel
theorem cls_432 : classOK 864 = true := by decide +kernel
theorem cls_433 : classOK 866 = true := by decide +kernel
theorem cls_434 : classOK 868 = true := by decide +kernel
theorem cls_435 : classOK 870 = true := by decide +kernel
theorem cls_436 : classOK 872 = true := by decide +kernel
theorem cls_437 : classOK 874 = true := by decide +kernel
theorem cls_438 : classOK 876 = true := by decide +kernel
theorem cls_439 : classOK 878 = true := by decide +kernel
theorem cls_440 : classOK 880 = true := by decide +kernel

theorem class_431 : ∀ i, 431 ≤ i → i < 441 → classOK (2 * i) = true := by
  intro i h1 h2
  interval_cases i
  · exact cls_431
  · exact cls_432
  · exact cls_433
  · exact cls_434
  · exact cls_435
  · exact cls_436
  · exact cls_437
  · exact cls_438
  · exact cls_439
  · exact cls_440

end PolygonLines.FL
