import PolygonLines.ExtDefs

/-! Kernel checks of the identities on the residue classes `2i` modulo `2520`, `941 ≤ i < 951`. -/

namespace PolygonLines.FL

theorem cls_941 : classOK 1882 = true := by decide +kernel
theorem cls_942 : classOK 1884 = true := by decide +kernel
theorem cls_943 : classOK 1886 = true := by decide +kernel
theorem cls_944 : classOK 1888 = true := by decide +kernel
theorem cls_945 : classOK 1890 = true := by decide +kernel
theorem cls_946 : classOK 1892 = true := by decide +kernel
theorem cls_947 : classOK 1894 = true := by decide +kernel
theorem cls_948 : classOK 1896 = true := by decide +kernel
theorem cls_949 : classOK 1898 = true := by decide +kernel
theorem cls_950 : classOK 1900 = true := by decide +kernel

theorem class_941 : ∀ i, 941 ≤ i → i < 951 → classOK (2 * i) = true := by
  intro i h1 h2
  interval_cases i
  · exact cls_941
  · exact cls_942
  · exact cls_943
  · exact cls_944
  · exact cls_945
  · exact cls_946
  · exact cls_947
  · exact cls_948
  · exact cls_949
  · exact cls_950

end PolygonLines.FL
