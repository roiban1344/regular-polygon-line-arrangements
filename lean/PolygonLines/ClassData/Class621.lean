import PolygonLines.ExtDefs

/-! Kernel checks of the identities on the residue classes `2i` modulo `2520`, `621 ≤ i < 631`. -/

namespace PolygonLines.FL

theorem cls_621 : classOK 1242 = true := by decide +kernel
theorem cls_622 : classOK 1244 = true := by decide +kernel
theorem cls_623 : classOK 1246 = true := by decide +kernel
theorem cls_624 : classOK 1248 = true := by decide +kernel
theorem cls_625 : classOK 1250 = true := by decide +kernel
theorem cls_626 : classOK 1252 = true := by decide +kernel
theorem cls_627 : classOK 1254 = true := by decide +kernel
theorem cls_628 : classOK 1256 = true := by decide +kernel
theorem cls_629 : classOK 1258 = true := by decide +kernel
theorem cls_630 : classOK 1260 = true := by decide +kernel

theorem class_621 : ∀ i, 621 ≤ i → i < 631 → classOK (2 * i) = true := by
  intro i h1 h2
  interval_cases i
  · exact cls_621
  · exact cls_622
  · exact cls_623
  · exact cls_624
  · exact cls_625
  · exact cls_626
  · exact cls_627
  · exact cls_628
  · exact cls_629
  · exact cls_630

end PolygonLines.FL
