import PolygonLines.ExtDefs

/-! Kernel checks of the identities on the residue classes `2i` modulo `2520`, `321 ≤ i < 331`. -/

namespace PolygonLines.FL

theorem cls_321 : classOK 642 = true := by decide +kernel
theorem cls_322 : classOK 644 = true := by decide +kernel
theorem cls_323 : classOK 646 = true := by decide +kernel
theorem cls_324 : classOK 648 = true := by decide +kernel
theorem cls_325 : classOK 650 = true := by decide +kernel
theorem cls_326 : classOK 652 = true := by decide +kernel
theorem cls_327 : classOK 654 = true := by decide +kernel
theorem cls_328 : classOK 656 = true := by decide +kernel
theorem cls_329 : classOK 658 = true := by decide +kernel
theorem cls_330 : classOK 660 = true := by decide +kernel

theorem class_321 : ∀ i, 321 ≤ i → i < 331 → classOK (2 * i) = true := by
  intro i h1 h2
  interval_cases i
  · exact cls_321
  · exact cls_322
  · exact cls_323
  · exact cls_324
  · exact cls_325
  · exact cls_326
  · exact cls_327
  · exact cls_328
  · exact cls_329
  · exact cls_330

end PolygonLines.FL
