import PolygonLines.ExtDefs

/-! Kernel checks of the identities on the residue classes `2i` modulo `2520`, `291 ≤ i < 301`. -/

namespace PolygonLines.FL

theorem cls_291 : classOK 582 = true := by decide +kernel
theorem cls_292 : classOK 584 = true := by decide +kernel
theorem cls_293 : classOK 586 = true := by decide +kernel
theorem cls_294 : classOK 588 = true := by decide +kernel
theorem cls_295 : classOK 590 = true := by decide +kernel
theorem cls_296 : classOK 592 = true := by decide +kernel
theorem cls_297 : classOK 594 = true := by decide +kernel
theorem cls_298 : classOK 596 = true := by decide +kernel
theorem cls_299 : classOK 598 = true := by decide +kernel
theorem cls_300 : classOK 600 = true := by decide +kernel

theorem class_291 : ∀ i, 291 ≤ i → i < 301 → classOK (2 * i) = true := by
  intro i h1 h2
  interval_cases i
  · exact cls_291
  · exact cls_292
  · exact cls_293
  · exact cls_294
  · exact cls_295
  · exact cls_296
  · exact cls_297
  · exact cls_298
  · exact cls_299
  · exact cls_300

end PolygonLines.FL
