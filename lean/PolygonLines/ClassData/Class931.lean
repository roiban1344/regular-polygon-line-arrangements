import PolygonLines.ExtDefs

/-! Kernel checks of the identities on the residue classes `2i` modulo `2520`, `931 ≤ i < 941`. -/

namespace PolygonLines.FL

theorem cls_931 : classOK 1862 = true := by decide +kernel
theorem cls_932 : classOK 1864 = true := by decide +kernel
theorem cls_933 : classOK 1866 = true := by decide +kernel
theorem cls_934 : classOK 1868 = true := by decide +kernel
theorem cls_935 : classOK 1870 = true := by decide +kernel
theorem cls_936 : classOK 1872 = true := by decide +kernel
theorem cls_937 : classOK 1874 = true := by decide +kernel
theorem cls_938 : classOK 1876 = true := by decide +kernel
theorem cls_939 : classOK 1878 = true := by decide +kernel
theorem cls_940 : classOK 1880 = true := by decide +kernel

theorem class_931 : ∀ i, 931 ≤ i → i < 941 → classOK (2 * i) = true := by
  intro i h1 h2
  interval_cases i
  · exact cls_931
  · exact cls_932
  · exact cls_933
  · exact cls_934
  · exact cls_935
  · exact cls_936
  · exact cls_937
  · exact cls_938
  · exact cls_939
  · exact cls_940

end PolygonLines.FL
