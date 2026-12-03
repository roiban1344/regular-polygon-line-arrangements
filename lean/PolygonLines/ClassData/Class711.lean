import PolygonLines.ExtDefs

/-! Kernel checks of the identities on the residue classes `2i` modulo `2520`, `711 ≤ i < 721`. -/

namespace PolygonLines.FL

theorem cls_711 : classOK 1422 = true := by decide +kernel
theorem cls_712 : classOK 1424 = true := by decide +kernel
theorem cls_713 : classOK 1426 = true := by decide +kernel
theorem cls_714 : classOK 1428 = true := by decide +kernel
theorem cls_715 : classOK 1430 = true := by decide +kernel
theorem cls_716 : classOK 1432 = true := by decide +kernel
theorem cls_717 : classOK 1434 = true := by decide +kernel
theorem cls_718 : classOK 1436 = true := by decide +kernel
theorem cls_719 : classOK 1438 = true := by decide +kernel
theorem cls_720 : classOK 1440 = true := by decide +kernel

theorem class_711 : ∀ i, 711 ≤ i → i < 721 → classOK (2 * i) = true := by
  intro i h1 h2
  interval_cases i
  · exact cls_711
  · exact cls_712
  · exact cls_713
  · exact cls_714
  · exact cls_715
  · exact cls_716
  · exact cls_717
  · exact cls_718
  · exact cls_719
  · exact cls_720

end PolygonLines.FL
