import PolygonLines.ExtDefs

/-! Kernel checks of the identities on the residue classes `2i` modulo `2520`, `801 ≤ i < 811`. -/

namespace PolygonLines.FL

theorem cls_801 : classOK 1602 = true := by decide +kernel
theorem cls_802 : classOK 1604 = true := by decide +kernel
theorem cls_803 : classOK 1606 = true := by decide +kernel
theorem cls_804 : classOK 1608 = true := by decide +kernel
theorem cls_805 : classOK 1610 = true := by decide +kernel
theorem cls_806 : classOK 1612 = true := by decide +kernel
theorem cls_807 : classOK 1614 = true := by decide +kernel
theorem cls_808 : classOK 1616 = true := by decide +kernel
theorem cls_809 : classOK 1618 = true := by decide +kernel
theorem cls_810 : classOK 1620 = true := by decide +kernel

theorem class_801 : ∀ i, 801 ≤ i → i < 811 → classOK (2 * i) = true := by
  intro i h1 h2
  interval_cases i
  · exact cls_801
  · exact cls_802
  · exact cls_803
  · exact cls_804
  · exact cls_805
  · exact cls_806
  · exact cls_807
  · exact cls_808
  · exact cls_809
  · exact cls_810

end PolygonLines.FL
