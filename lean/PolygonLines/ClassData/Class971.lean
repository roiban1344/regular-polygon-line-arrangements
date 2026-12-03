import PolygonLines.ExtDefs

/-! Kernel checks of the identities on the residue classes `2i` modulo `2520`, `971 ≤ i < 981`. -/

namespace PolygonLines.FL

theorem cls_971 : classOK 1942 = true := by decide +kernel
theorem cls_972 : classOK 1944 = true := by decide +kernel
theorem cls_973 : classOK 1946 = true := by decide +kernel
theorem cls_974 : classOK 1948 = true := by decide +kernel
theorem cls_975 : classOK 1950 = true := by decide +kernel
theorem cls_976 : classOK 1952 = true := by decide +kernel
theorem cls_977 : classOK 1954 = true := by decide +kernel
theorem cls_978 : classOK 1956 = true := by decide +kernel
theorem cls_979 : classOK 1958 = true := by decide +kernel
theorem cls_980 : classOK 1960 = true := by decide +kernel

theorem class_971 : ∀ i, 971 ≤ i → i < 981 → classOK (2 * i) = true := by
  intro i h1 h2
  interval_cases i
  · exact cls_971
  · exact cls_972
  · exact cls_973
  · exact cls_974
  · exact cls_975
  · exact cls_976
  · exact cls_977
  · exact cls_978
  · exact cls_979
  · exact cls_980

end PolygonLines.FL
