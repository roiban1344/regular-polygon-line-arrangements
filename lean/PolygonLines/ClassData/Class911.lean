import PolygonLines.ExtDefs

/-! Kernel checks of the identities on the residue classes `2i` modulo `2520`, `911 ≤ i < 921`. -/

namespace PolygonLines.FL

theorem cls_911 : classOK 1822 = true := by decide +kernel
theorem cls_912 : classOK 1824 = true := by decide +kernel
theorem cls_913 : classOK 1826 = true := by decide +kernel
theorem cls_914 : classOK 1828 = true := by decide +kernel
theorem cls_915 : classOK 1830 = true := by decide +kernel
theorem cls_916 : classOK 1832 = true := by decide +kernel
theorem cls_917 : classOK 1834 = true := by decide +kernel
theorem cls_918 : classOK 1836 = true := by decide +kernel
theorem cls_919 : classOK 1838 = true := by decide +kernel
theorem cls_920 : classOK 1840 = true := by decide +kernel

theorem class_911 : ∀ i, 911 ≤ i → i < 921 → classOK (2 * i) = true := by
  intro i h1 h2
  interval_cases i
  · exact cls_911
  · exact cls_912
  · exact cls_913
  · exact cls_914
  · exact cls_915
  · exact cls_916
  · exact cls_917
  · exact cls_918
  · exact cls_919
  · exact cls_920

end PolygonLines.FL
