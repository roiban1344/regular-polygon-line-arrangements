import PolygonLines.ExtDefs

/-! Kernel checks of the identities on the residue classes `2i` modulo `2520`, `871 ≤ i < 881`. -/

namespace PolygonLines.FL

theorem cls_871 : classOK 1742 = true := by decide +kernel
theorem cls_872 : classOK 1744 = true := by decide +kernel
theorem cls_873 : classOK 1746 = true := by decide +kernel
theorem cls_874 : classOK 1748 = true := by decide +kernel
theorem cls_875 : classOK 1750 = true := by decide +kernel
theorem cls_876 : classOK 1752 = true := by decide +kernel
theorem cls_877 : classOK 1754 = true := by decide +kernel
theorem cls_878 : classOK 1756 = true := by decide +kernel
theorem cls_879 : classOK 1758 = true := by decide +kernel
theorem cls_880 : classOK 1760 = true := by decide +kernel

theorem class_871 : ∀ i, 871 ≤ i → i < 881 → classOK (2 * i) = true := by
  intro i h1 h2
  interval_cases i
  · exact cls_871
  · exact cls_872
  · exact cls_873
  · exact cls_874
  · exact cls_875
  · exact cls_876
  · exact cls_877
  · exact cls_878
  · exact cls_879
  · exact cls_880

end PolygonLines.FL
