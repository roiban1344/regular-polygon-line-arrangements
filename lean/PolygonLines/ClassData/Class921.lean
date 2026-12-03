import PolygonLines.ExtDefs

/-! Kernel checks of the identities on the residue classes `2i` modulo `2520`, `921 ≤ i < 931`. -/

namespace PolygonLines.FL

theorem cls_921 : classOK 1842 = true := by decide +kernel
theorem cls_922 : classOK 1844 = true := by decide +kernel
theorem cls_923 : classOK 1846 = true := by decide +kernel
theorem cls_924 : classOK 1848 = true := by decide +kernel
theorem cls_925 : classOK 1850 = true := by decide +kernel
theorem cls_926 : classOK 1852 = true := by decide +kernel
theorem cls_927 : classOK 1854 = true := by decide +kernel
theorem cls_928 : classOK 1856 = true := by decide +kernel
theorem cls_929 : classOK 1858 = true := by decide +kernel
theorem cls_930 : classOK 1860 = true := by decide +kernel

theorem class_921 : ∀ i, 921 ≤ i → i < 931 → classOK (2 * i) = true := by
  intro i h1 h2
  interval_cases i
  · exact cls_921
  · exact cls_922
  · exact cls_923
  · exact cls_924
  · exact cls_925
  · exact cls_926
  · exact cls_927
  · exact cls_928
  · exact cls_929
  · exact cls_930

end PolygonLines.FL
