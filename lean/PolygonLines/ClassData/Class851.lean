import PolygonLines.ExtDefs

/-! Kernel checks of the identities on the residue classes `2i` modulo `2520`, `851 ≤ i < 861`. -/

namespace PolygonLines.FL

theorem cls_851 : classOK 1702 = true := by decide +kernel
theorem cls_852 : classOK 1704 = true := by decide +kernel
theorem cls_853 : classOK 1706 = true := by decide +kernel
theorem cls_854 : classOK 1708 = true := by decide +kernel
theorem cls_855 : classOK 1710 = true := by decide +kernel
theorem cls_856 : classOK 1712 = true := by decide +kernel
theorem cls_857 : classOK 1714 = true := by decide +kernel
theorem cls_858 : classOK 1716 = true := by decide +kernel
theorem cls_859 : classOK 1718 = true := by decide +kernel
theorem cls_860 : classOK 1720 = true := by decide +kernel

theorem class_851 : ∀ i, 851 ≤ i → i < 861 → classOK (2 * i) = true := by
  intro i h1 h2
  interval_cases i
  · exact cls_851
  · exact cls_852
  · exact cls_853
  · exact cls_854
  · exact cls_855
  · exact cls_856
  · exact cls_857
  · exact cls_858
  · exact cls_859
  · exact cls_860

end PolygonLines.FL
