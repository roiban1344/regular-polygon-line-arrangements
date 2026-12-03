import PolygonLines.ExtDefs

/-! Kernel checks of the identities on the residue classes `2i` modulo `2520`, `671 ≤ i < 681`. -/

namespace PolygonLines.FL

theorem cls_671 : classOK 1342 = true := by decide +kernel
theorem cls_672 : classOK 1344 = true := by decide +kernel
theorem cls_673 : classOK 1346 = true := by decide +kernel
theorem cls_674 : classOK 1348 = true := by decide +kernel
theorem cls_675 : classOK 1350 = true := by decide +kernel
theorem cls_676 : classOK 1352 = true := by decide +kernel
theorem cls_677 : classOK 1354 = true := by decide +kernel
theorem cls_678 : classOK 1356 = true := by decide +kernel
theorem cls_679 : classOK 1358 = true := by decide +kernel
theorem cls_680 : classOK 1360 = true := by decide +kernel

theorem class_671 : ∀ i, 671 ≤ i → i < 681 → classOK (2 * i) = true := by
  intro i h1 h2
  interval_cases i
  · exact cls_671
  · exact cls_672
  · exact cls_673
  · exact cls_674
  · exact cls_675
  · exact cls_676
  · exact cls_677
  · exact cls_678
  · exact cls_679
  · exact cls_680

end PolygonLines.FL
