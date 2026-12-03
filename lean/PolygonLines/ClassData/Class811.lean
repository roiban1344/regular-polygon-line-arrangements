import PolygonLines.ExtDefs

/-! Kernel checks of the identities on the residue classes `2i` modulo `2520`, `811 ≤ i < 821`. -/

namespace PolygonLines.FL

theorem cls_811 : classOK 1622 = true := by decide +kernel
theorem cls_812 : classOK 1624 = true := by decide +kernel
theorem cls_813 : classOK 1626 = true := by decide +kernel
theorem cls_814 : classOK 1628 = true := by decide +kernel
theorem cls_815 : classOK 1630 = true := by decide +kernel
theorem cls_816 : classOK 1632 = true := by decide +kernel
theorem cls_817 : classOK 1634 = true := by decide +kernel
theorem cls_818 : classOK 1636 = true := by decide +kernel
theorem cls_819 : classOK 1638 = true := by decide +kernel
theorem cls_820 : classOK 1640 = true := by decide +kernel

theorem class_811 : ∀ i, 811 ≤ i → i < 821 → classOK (2 * i) = true := by
  intro i h1 h2
  interval_cases i
  · exact cls_811
  · exact cls_812
  · exact cls_813
  · exact cls_814
  · exact cls_815
  · exact cls_816
  · exact cls_817
  · exact cls_818
  · exact cls_819
  · exact cls_820

end PolygonLines.FL
