import PolygonLines.ExtDefs

/-! Kernel checks of the identities on the residue classes `2i` modulo `2520`, `881 ≤ i < 891`. -/

namespace PolygonLines.FL

theorem cls_881 : classOK 1762 = true := by decide +kernel
theorem cls_882 : classOK 1764 = true := by decide +kernel
theorem cls_883 : classOK 1766 = true := by decide +kernel
theorem cls_884 : classOK 1768 = true := by decide +kernel
theorem cls_885 : classOK 1770 = true := by decide +kernel
theorem cls_886 : classOK 1772 = true := by decide +kernel
theorem cls_887 : classOK 1774 = true := by decide +kernel
theorem cls_888 : classOK 1776 = true := by decide +kernel
theorem cls_889 : classOK 1778 = true := by decide +kernel
theorem cls_890 : classOK 1780 = true := by decide +kernel

theorem class_881 : ∀ i, 881 ≤ i → i < 891 → classOK (2 * i) = true := by
  intro i h1 h2
  interval_cases i
  · exact cls_881
  · exact cls_882
  · exact cls_883
  · exact cls_884
  · exact cls_885
  · exact cls_886
  · exact cls_887
  · exact cls_888
  · exact cls_889
  · exact cls_890

end PolygonLines.FL
