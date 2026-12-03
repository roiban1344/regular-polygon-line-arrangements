import PolygonLines.ExtDefs

/-! Kernel checks of the identities on the residue classes `2i` modulo `2520`, `301 ≤ i < 311`. -/

namespace PolygonLines.FL

theorem cls_301 : classOK 602 = true := by decide +kernel
theorem cls_302 : classOK 604 = true := by decide +kernel
theorem cls_303 : classOK 606 = true := by decide +kernel
theorem cls_304 : classOK 608 = true := by decide +kernel
theorem cls_305 : classOK 610 = true := by decide +kernel
theorem cls_306 : classOK 612 = true := by decide +kernel
theorem cls_307 : classOK 614 = true := by decide +kernel
theorem cls_308 : classOK 616 = true := by decide +kernel
theorem cls_309 : classOK 618 = true := by decide +kernel
theorem cls_310 : classOK 620 = true := by decide +kernel

theorem class_301 : ∀ i, 301 ≤ i → i < 311 → classOK (2 * i) = true := by
  intro i h1 h2
  interval_cases i
  · exact cls_301
  · exact cls_302
  · exact cls_303
  · exact cls_304
  · exact cls_305
  · exact cls_306
  · exact cls_307
  · exact cls_308
  · exact cls_309
  · exact cls_310

end PolygonLines.FL
