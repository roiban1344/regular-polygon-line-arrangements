import PolygonLines.ExtDefs

/-! Kernel checks of the identities on the residue classes `2i` modulo `2520`, `611 ≤ i < 621`. -/

namespace PolygonLines.FL

theorem cls_611 : classOK 1222 = true := by decide +kernel
theorem cls_612 : classOK 1224 = true := by decide +kernel
theorem cls_613 : classOK 1226 = true := by decide +kernel
theorem cls_614 : classOK 1228 = true := by decide +kernel
theorem cls_615 : classOK 1230 = true := by decide +kernel
theorem cls_616 : classOK 1232 = true := by decide +kernel
theorem cls_617 : classOK 1234 = true := by decide +kernel
theorem cls_618 : classOK 1236 = true := by decide +kernel
theorem cls_619 : classOK 1238 = true := by decide +kernel
theorem cls_620 : classOK 1240 = true := by decide +kernel

theorem class_611 : ∀ i, 611 ≤ i → i < 621 → classOK (2 * i) = true := by
  intro i h1 h2
  interval_cases i
  · exact cls_611
  · exact cls_612
  · exact cls_613
  · exact cls_614
  · exact cls_615
  · exact cls_616
  · exact cls_617
  · exact cls_618
  · exact cls_619
  · exact cls_620

end PolygonLines.FL
