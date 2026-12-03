import PolygonLines.ExtDefs

/-! Kernel checks of the identities on the residue classes `2i` modulo `2520`, `701 ≤ i < 711`. -/

namespace PolygonLines.FL

theorem cls_701 : classOK 1402 = true := by decide +kernel
theorem cls_702 : classOK 1404 = true := by decide +kernel
theorem cls_703 : classOK 1406 = true := by decide +kernel
theorem cls_704 : classOK 1408 = true := by decide +kernel
theorem cls_705 : classOK 1410 = true := by decide +kernel
theorem cls_706 : classOK 1412 = true := by decide +kernel
theorem cls_707 : classOK 1414 = true := by decide +kernel
theorem cls_708 : classOK 1416 = true := by decide +kernel
theorem cls_709 : classOK 1418 = true := by decide +kernel
theorem cls_710 : classOK 1420 = true := by decide +kernel

theorem class_701 : ∀ i, 701 ≤ i → i < 711 → classOK (2 * i) = true := by
  intro i h1 h2
  interval_cases i
  · exact cls_701
  · exact cls_702
  · exact cls_703
  · exact cls_704
  · exact cls_705
  · exact cls_706
  · exact cls_707
  · exact cls_708
  · exact cls_709
  · exact cls_710

end PolygonLines.FL
