import PolygonLines.ExtDefs

/-! Kernel checks of the identities on the residue classes `2i` modulo `2520`, `641 ≤ i < 651`. -/

namespace PolygonLines.FL

theorem cls_641 : classOK 1282 = true := by decide +kernel
theorem cls_642 : classOK 1284 = true := by decide +kernel
theorem cls_643 : classOK 1286 = true := by decide +kernel
theorem cls_644 : classOK 1288 = true := by decide +kernel
theorem cls_645 : classOK 1290 = true := by decide +kernel
theorem cls_646 : classOK 1292 = true := by decide +kernel
theorem cls_647 : classOK 1294 = true := by decide +kernel
theorem cls_648 : classOK 1296 = true := by decide +kernel
theorem cls_649 : classOK 1298 = true := by decide +kernel
theorem cls_650 : classOK 1300 = true := by decide +kernel

theorem class_641 : ∀ i, 641 ≤ i → i < 651 → classOK (2 * i) = true := by
  intro i h1 h2
  interval_cases i
  · exact cls_641
  · exact cls_642
  · exact cls_643
  · exact cls_644
  · exact cls_645
  · exact cls_646
  · exact cls_647
  · exact cls_648
  · exact cls_649
  · exact cls_650

end PolygonLines.FL
