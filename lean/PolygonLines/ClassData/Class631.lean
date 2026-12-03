import PolygonLines.ExtDefs

/-! Kernel checks of the identities on the residue classes `2i` modulo `2520`, `631 ≤ i < 641`. -/

namespace PolygonLines.FL

theorem cls_631 : classOK 1262 = true := by decide +kernel
theorem cls_632 : classOK 1264 = true := by decide +kernel
theorem cls_633 : classOK 1266 = true := by decide +kernel
theorem cls_634 : classOK 1268 = true := by decide +kernel
theorem cls_635 : classOK 1270 = true := by decide +kernel
theorem cls_636 : classOK 1272 = true := by decide +kernel
theorem cls_637 : classOK 1274 = true := by decide +kernel
theorem cls_638 : classOK 1276 = true := by decide +kernel
theorem cls_639 : classOK 1278 = true := by decide +kernel
theorem cls_640 : classOK 1280 = true := by decide +kernel

theorem class_631 : ∀ i, 631 ≤ i → i < 641 → classOK (2 * i) = true := by
  intro i h1 h2
  interval_cases i
  · exact cls_631
  · exact cls_632
  · exact cls_633
  · exact cls_634
  · exact cls_635
  · exact cls_636
  · exact cls_637
  · exact cls_638
  · exact cls_639
  · exact cls_640

end PolygonLines.FL
