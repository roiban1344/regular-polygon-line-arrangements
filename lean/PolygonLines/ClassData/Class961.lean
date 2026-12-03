import PolygonLines.ExtDefs

/-! Kernel checks of the identities on the residue classes `2i` modulo `2520`, `961 ≤ i < 971`. -/

namespace PolygonLines.FL

theorem cls_961 : classOK 1922 = true := by decide +kernel
theorem cls_962 : classOK 1924 = true := by decide +kernel
theorem cls_963 : classOK 1926 = true := by decide +kernel
theorem cls_964 : classOK 1928 = true := by decide +kernel
theorem cls_965 : classOK 1930 = true := by decide +kernel
theorem cls_966 : classOK 1932 = true := by decide +kernel
theorem cls_967 : classOK 1934 = true := by decide +kernel
theorem cls_968 : classOK 1936 = true := by decide +kernel
theorem cls_969 : classOK 1938 = true := by decide +kernel
theorem cls_970 : classOK 1940 = true := by decide +kernel

theorem class_961 : ∀ i, 961 ≤ i → i < 971 → classOK (2 * i) = true := by
  intro i h1 h2
  interval_cases i
  · exact cls_961
  · exact cls_962
  · exact cls_963
  · exact cls_964
  · exact cls_965
  · exact cls_966
  · exact cls_967
  · exact cls_968
  · exact cls_969
  · exact cls_970

end PolygonLines.FL
