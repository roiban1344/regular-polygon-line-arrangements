import PolygonLines.ExtDefs

/-! Kernel checks of the identities on the residue classes `2i` modulo `2520`, `1011 ≤ i < 1021`. -/

namespace PolygonLines.FL

theorem cls_1011 : classOK 2022 = true := by decide +kernel
theorem cls_1012 : classOK 2024 = true := by decide +kernel
theorem cls_1013 : classOK 2026 = true := by decide +kernel
theorem cls_1014 : classOK 2028 = true := by decide +kernel
theorem cls_1015 : classOK 2030 = true := by decide +kernel
theorem cls_1016 : classOK 2032 = true := by decide +kernel
theorem cls_1017 : classOK 2034 = true := by decide +kernel
theorem cls_1018 : classOK 2036 = true := by decide +kernel
theorem cls_1019 : classOK 2038 = true := by decide +kernel
theorem cls_1020 : classOK 2040 = true := by decide +kernel

theorem class_1011 : ∀ i, 1011 ≤ i → i < 1021 → classOK (2 * i) = true := by
  intro i h1 h2
  interval_cases i
  · exact cls_1011
  · exact cls_1012
  · exact cls_1013
  · exact cls_1014
  · exact cls_1015
  · exact cls_1016
  · exact cls_1017
  · exact cls_1018
  · exact cls_1019
  · exact cls_1020

end PolygonLines.FL
