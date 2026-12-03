import PolygonLines.ExtDefs

/-! Kernel checks of the identities on the residue classes `2i` modulo `2520`, `981 ≤ i < 991`. -/

namespace PolygonLines.FL

theorem cls_981 : classOK 1962 = true := by decide +kernel
theorem cls_982 : classOK 1964 = true := by decide +kernel
theorem cls_983 : classOK 1966 = true := by decide +kernel
theorem cls_984 : classOK 1968 = true := by decide +kernel
theorem cls_985 : classOK 1970 = true := by decide +kernel
theorem cls_986 : classOK 1972 = true := by decide +kernel
theorem cls_987 : classOK 1974 = true := by decide +kernel
theorem cls_988 : classOK 1976 = true := by decide +kernel
theorem cls_989 : classOK 1978 = true := by decide +kernel
theorem cls_990 : classOK 1980 = true := by decide +kernel

theorem class_981 : ∀ i, 981 ≤ i → i < 991 → classOK (2 * i) = true := by
  intro i h1 h2
  interval_cases i
  · exact cls_981
  · exact cls_982
  · exact cls_983
  · exact cls_984
  · exact cls_985
  · exact cls_986
  · exact cls_987
  · exact cls_988
  · exact cls_989
  · exact cls_990

end PolygonLines.FL
