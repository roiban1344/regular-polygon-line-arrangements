import PolygonLines.ExtDefs

/-! Kernel checks of the identities on the residue classes `2i` modulo `2520`, `531 ≤ i < 541`. -/

namespace PolygonLines.FL

theorem cls_531 : classOK 1062 = true := by decide +kernel
theorem cls_532 : classOK 1064 = true := by decide +kernel
theorem cls_533 : classOK 1066 = true := by decide +kernel
theorem cls_534 : classOK 1068 = true := by decide +kernel
theorem cls_535 : classOK 1070 = true := by decide +kernel
theorem cls_536 : classOK 1072 = true := by decide +kernel
theorem cls_537 : classOK 1074 = true := by decide +kernel
theorem cls_538 : classOK 1076 = true := by decide +kernel
theorem cls_539 : classOK 1078 = true := by decide +kernel
theorem cls_540 : classOK 1080 = true := by decide +kernel

theorem class_531 : ∀ i, 531 ≤ i → i < 541 → classOK (2 * i) = true := by
  intro i h1 h2
  interval_cases i
  · exact cls_531
  · exact cls_532
  · exact cls_533
  · exact cls_534
  · exact cls_535
  · exact cls_536
  · exact cls_537
  · exact cls_538
  · exact cls_539
  · exact cls_540

end PolygonLines.FL
