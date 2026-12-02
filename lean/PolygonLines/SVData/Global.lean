import PolygonLines.SVData.Check0
import PolygonLines.SVData.Check300
import PolygonLines.SVData.Check600
import PolygonLines.SVData.Check900
import PolygonLines.SVData.Check1200
import PolygonLines.SVData.Check1500
import PolygonLines.SVData.Check1800
import PolygonLines.SVData.Check2100
import PolygonLines.SVData.Check2400

/-! The global checks of the steps. -/

namespace PolygonLines.FL

/-- The cover of three lines off `H`. -/
def SV : List (List (List ℤ)) := covOf U3u U3es U3is

theorem SV_len : SV.length = SVF.length := by decide +kernel

theorem SV_sorted : sortedB (SVG.map (·.code)) = true := by decide +kernel

theorem SV_GT : treeOK SVG SVGT default = true := by decide +kernel

theorem SV_FT : treeOK SVF SVFT default = true := by decide +kernel

theorem SV_fOK : (((covOf U3u U3es U3is).zip SVF).zipIdx).all (fOK SVG SVGT) = true := by
  have h0 := all_take_zero (((covOf U3u U3es U3is).zip SVF).zipIdx) (fOK SVG SVGT)
  have h1 := all_take_step h0 (by norm_num) SV_F_0
  have h2 := all_take_step h1 (by norm_num) SV_F_300
  have h3 := all_take_step h2 (by norm_num) SV_F_600
  have h4 := all_take_step h3 (by norm_num) SV_F_900
  have h5 := all_take_step h4 (by norm_num) SV_F_1200
  have h6 := all_take_step h5 (by norm_num) SV_F_1500
  have h7 := all_take_step h6 (by norm_num) SV_F_1800
  have h8 := all_take_step h7 (by norm_num) SV_F_2100
  have h9 := all_take_step h8 (by norm_num) SV_F_2400
  exact all_of_take h9 (by decide +kernel)

theorem SV_global : stepGlobal SVG SVGT SV SVF SVFT = true := by
  unfold stepGlobal
  simp only [Bool.and_eq_true, beq_iff_eq]
  exact ⟨⟨⟨⟨SV_len, SV_sorted⟩, SV_GT⟩, SV_FT⟩, SV_fOK⟩

end PolygonLines.FL
