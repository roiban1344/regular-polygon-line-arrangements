import PolygonLines.ExtDefs

/-! Kernel checks of the identities on the residue classes `2i` modulo `2520`, `721 ≤ i < 731`. -/

namespace PolygonLines.FL

theorem cls_721 : classOK 1442 = true := by decide +kernel
theorem cls_722 : classOK 1444 = true := by decide +kernel
theorem cls_723 : classOK 1446 = true := by decide +kernel
theorem cls_724 : classOK 1448 = true := by decide +kernel
theorem cls_725 : classOK 1450 = true := by decide +kernel
theorem cls_726 : classOK 1452 = true := by decide +kernel
theorem cls_727 : classOK 1454 = true := by decide +kernel
theorem cls_728 : classOK 1456 = true := by decide +kernel
theorem cls_729 : classOK 1458 = true := by decide +kernel
theorem cls_730 : classOK 1460 = true := by decide +kernel

theorem class_721 : ∀ i, 721 ≤ i → i < 731 → classOK (2 * i) = true := by
  intro i h1 h2
  interval_cases i
  · exact cls_721
  · exact cls_722
  · exact cls_723
  · exact cls_724
  · exact cls_725
  · exact cls_726
  · exact cls_727
  · exact cls_728
  · exact cls_729
  · exact cls_730

end PolygonLines.FL
