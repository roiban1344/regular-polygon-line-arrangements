import PolygonLines.ExtDefs

/-! Kernel checks of the identities on the residue classes `2i` modulo `2520`, `381 ≤ i < 391`. -/

namespace PolygonLines.FL

theorem cls_381 : classOK 762 = true := by decide +kernel
theorem cls_382 : classOK 764 = true := by decide +kernel
theorem cls_383 : classOK 766 = true := by decide +kernel
theorem cls_384 : classOK 768 = true := by decide +kernel
theorem cls_385 : classOK 770 = true := by decide +kernel
theorem cls_386 : classOK 772 = true := by decide +kernel
theorem cls_387 : classOK 774 = true := by decide +kernel
theorem cls_388 : classOK 776 = true := by decide +kernel
theorem cls_389 : classOK 778 = true := by decide +kernel
theorem cls_390 : classOK 780 = true := by decide +kernel

theorem class_381 : ∀ i, 381 ≤ i → i < 391 → classOK (2 * i) = true := by
  intro i h1 h2
  interval_cases i
  · exact cls_381
  · exact cls_382
  · exact cls_383
  · exact cls_384
  · exact cls_385
  · exact cls_386
  · exact cls_387
  · exact cls_388
  · exact cls_389
  · exact cls_390

end PolygonLines.FL
