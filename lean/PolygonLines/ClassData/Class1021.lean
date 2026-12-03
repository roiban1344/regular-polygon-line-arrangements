import PolygonLines.ExtDefs

/-! Kernel checks of the identities on the residue classes `2i` modulo `2520`, `1021 ≤ i < 1031`. -/

namespace PolygonLines.FL

theorem cls_1021 : classOK 2042 = true := by decide +kernel
theorem cls_1022 : classOK 2044 = true := by decide +kernel
theorem cls_1023 : classOK 2046 = true := by decide +kernel
theorem cls_1024 : classOK 2048 = true := by decide +kernel
theorem cls_1025 : classOK 2050 = true := by decide +kernel
theorem cls_1026 : classOK 2052 = true := by decide +kernel
theorem cls_1027 : classOK 2054 = true := by decide +kernel
theorem cls_1028 : classOK 2056 = true := by decide +kernel
theorem cls_1029 : classOK 2058 = true := by decide +kernel
theorem cls_1030 : classOK 2060 = true := by decide +kernel

theorem class_1021 : ∀ i, 1021 ≤ i → i < 1031 → classOK (2 * i) = true := by
  intro i h1 h2
  interval_cases i
  · exact cls_1021
  · exact cls_1022
  · exact cls_1023
  · exact cls_1024
  · exact cls_1025
  · exact cls_1026
  · exact cls_1027
  · exact cls_1028
  · exact cls_1029
  · exact cls_1030

end PolygonLines.FL
