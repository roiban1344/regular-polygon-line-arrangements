import PolygonLines.ExtDefs

/-! Kernel checks of the identities on the residue classes `2i` modulo `2520`, `601 ≤ i < 611`. -/

namespace PolygonLines.FL

theorem cls_601 : classOK 1202 = true := by decide +kernel
theorem cls_602 : classOK 1204 = true := by decide +kernel
theorem cls_603 : classOK 1206 = true := by decide +kernel
theorem cls_604 : classOK 1208 = true := by decide +kernel
theorem cls_605 : classOK 1210 = true := by decide +kernel
theorem cls_606 : classOK 1212 = true := by decide +kernel
theorem cls_607 : classOK 1214 = true := by decide +kernel
theorem cls_608 : classOK 1216 = true := by decide +kernel
theorem cls_609 : classOK 1218 = true := by decide +kernel
theorem cls_610 : classOK 1220 = true := by decide +kernel

theorem class_601 : ∀ i, 601 ≤ i → i < 611 → classOK (2 * i) = true := by
  intro i h1 h2
  interval_cases i
  · exact cls_601
  · exact cls_602
  · exact cls_603
  · exact cls_604
  · exact cls_605
  · exact cls_606
  · exact cls_607
  · exact cls_608
  · exact cls_609
  · exact cls_610

end PolygonLines.FL
