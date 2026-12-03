import PolygonLines.ExtDefs

/-! Kernel checks of the identities on the residue classes `2i` modulo `2520`, `661 ≤ i < 671`. -/

namespace PolygonLines.FL

theorem cls_661 : classOK 1322 = true := by decide +kernel
theorem cls_662 : classOK 1324 = true := by decide +kernel
theorem cls_663 : classOK 1326 = true := by decide +kernel
theorem cls_664 : classOK 1328 = true := by decide +kernel
theorem cls_665 : classOK 1330 = true := by decide +kernel
theorem cls_666 : classOK 1332 = true := by decide +kernel
theorem cls_667 : classOK 1334 = true := by decide +kernel
theorem cls_668 : classOK 1336 = true := by decide +kernel
theorem cls_669 : classOK 1338 = true := by decide +kernel
theorem cls_670 : classOK 1340 = true := by decide +kernel

theorem class_661 : ∀ i, 661 ≤ i → i < 671 → classOK (2 * i) = true := by
  intro i h1 h2
  interval_cases i
  · exact cls_661
  · exact cls_662
  · exact cls_663
  · exact cls_664
  · exact cls_665
  · exact cls_666
  · exact cls_667
  · exact cls_668
  · exact cls_669
  · exact cls_670

end PolygonLines.FL
