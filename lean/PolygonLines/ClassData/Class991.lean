import PolygonLines.ExtDefs

/-! Kernel checks of the identities on the residue classes `2i` modulo `2520`, `991 ≤ i < 1001`. -/

namespace PolygonLines.FL

theorem cls_991 : classOK 1982 = true := by decide +kernel
theorem cls_992 : classOK 1984 = true := by decide +kernel
theorem cls_993 : classOK 1986 = true := by decide +kernel
theorem cls_994 : classOK 1988 = true := by decide +kernel
theorem cls_995 : classOK 1990 = true := by decide +kernel
theorem cls_996 : classOK 1992 = true := by decide +kernel
theorem cls_997 : classOK 1994 = true := by decide +kernel
theorem cls_998 : classOK 1996 = true := by decide +kernel
theorem cls_999 : classOK 1998 = true := by decide +kernel
theorem cls_1000 : classOK 2000 = true := by decide +kernel

theorem class_991 : ∀ i, 991 ≤ i → i < 1001 → classOK (2 * i) = true := by
  intro i h1 h2
  interval_cases i
  · exact cls_991
  · exact cls_992
  · exact cls_993
  · exact cls_994
  · exact cls_995
  · exact cls_996
  · exact cls_997
  · exact cls_998
  · exact cls_999
  · exact cls_1000

end PolygonLines.FL
