import PolygonLines.ExtDefs

/-! Kernel checks of the identities on the residue classes `2i` modulo `2520`, `651 ≤ i < 661`. -/

namespace PolygonLines.FL

theorem cls_651 : classOK 1302 = true := by decide +kernel
theorem cls_652 : classOK 1304 = true := by decide +kernel
theorem cls_653 : classOK 1306 = true := by decide +kernel
theorem cls_654 : classOK 1308 = true := by decide +kernel
theorem cls_655 : classOK 1310 = true := by decide +kernel
theorem cls_656 : classOK 1312 = true := by decide +kernel
theorem cls_657 : classOK 1314 = true := by decide +kernel
theorem cls_658 : classOK 1316 = true := by decide +kernel
theorem cls_659 : classOK 1318 = true := by decide +kernel
theorem cls_660 : classOK 1320 = true := by decide +kernel

theorem class_651 : ∀ i, 651 ≤ i → i < 661 → classOK (2 * i) = true := by
  intro i h1 h2
  interval_cases i
  · exact cls_651
  · exact cls_652
  · exact cls_653
  · exact cls_654
  · exact cls_655
  · exact cls_656
  · exact cls_657
  · exact cls_658
  · exact cls_659
  · exact cls_660

end PolygonLines.FL
