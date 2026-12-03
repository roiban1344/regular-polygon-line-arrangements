import PolygonLines.ExtDefs

/-! Kernel checks of the identities on the residue classes `2i` modulo `2520`, `1001 ≤ i < 1011`. -/

namespace PolygonLines.FL

theorem cls_1001 : classOK 2002 = true := by decide +kernel
theorem cls_1002 : classOK 2004 = true := by decide +kernel
theorem cls_1003 : classOK 2006 = true := by decide +kernel
theorem cls_1004 : classOK 2008 = true := by decide +kernel
theorem cls_1005 : classOK 2010 = true := by decide +kernel
theorem cls_1006 : classOK 2012 = true := by decide +kernel
theorem cls_1007 : classOK 2014 = true := by decide +kernel
theorem cls_1008 : classOK 2016 = true := by decide +kernel
theorem cls_1009 : classOK 2018 = true := by decide +kernel
theorem cls_1010 : classOK 2020 = true := by decide +kernel

theorem class_1001 : ∀ i, 1001 ≤ i → i < 1011 → classOK (2 * i) = true := by
  intro i h1 h2
  interval_cases i
  · exact cls_1001
  · exact cls_1002
  · exact cls_1003
  · exact cls_1004
  · exact cls_1005
  · exact cls_1006
  · exact cls_1007
  · exact cls_1008
  · exact cls_1009
  · exact cls_1010

end PolygonLines.FL
