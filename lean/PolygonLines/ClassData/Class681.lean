import PolygonLines.ExtDefs

/-! Kernel checks of the identities on the residue classes `2i` modulo `2520`, `681 ≤ i < 691`. -/

namespace PolygonLines.FL

theorem cls_681 : classOK 1362 = true := by decide +kernel
theorem cls_682 : classOK 1364 = true := by decide +kernel
theorem cls_683 : classOK 1366 = true := by decide +kernel
theorem cls_684 : classOK 1368 = true := by decide +kernel
theorem cls_685 : classOK 1370 = true := by decide +kernel
theorem cls_686 : classOK 1372 = true := by decide +kernel
theorem cls_687 : classOK 1374 = true := by decide +kernel
theorem cls_688 : classOK 1376 = true := by decide +kernel
theorem cls_689 : classOK 1378 = true := by decide +kernel
theorem cls_690 : classOK 1380 = true := by decide +kernel

theorem class_681 : ∀ i, 681 ≤ i → i < 691 → classOK (2 * i) = true := by
  intro i h1 h2
  interval_cases i
  · exact cls_681
  · exact cls_682
  · exact cls_683
  · exact cls_684
  · exact cls_685
  · exact cls_686
  · exact cls_687
  · exact cls_688
  · exact cls_689
  · exact cls_690

end PolygonLines.FL
