import PolygonLines.S6Data.Check0
import PolygonLines.S6Data.Check2
import PolygonLines.S6Data.Check4
import PolygonLines.S6Data.Check6
import PolygonLines.S6Data.Check14
import PolygonLines.S6Data.Check46
import PolygonLines.S6Data.Check79
import PolygonLines.S6Data.Check111
import PolygonLines.S6Data.Check142
import PolygonLines.S6Data.Check175
import PolygonLines.S6Data.Check207
import PolygonLines.S6Data.Check240

/-! The checks of step 6. -/

namespace PolygonLines.FL

theorem S6_len : (covOf U5u U5es U5is).length = S6A.length := by decide +kernel

theorem S6_aOK : ((covOf U5u U5es U5is).zip S6A).all (fun x => aOK 6 SVG SVGT SV SVF SVFT (nonPts SV SVF) (pts SV SVF) x.1 x.2) = true := by
  have h0 := all_take_zero ((covOf U5u U5es U5is).zip S6A) (fun x => aOK 6 SVG SVGT SV SVF SVFT (nonPts SV SVF) (pts SV SVF) x.1 x.2)
  have h1 := all_take_step h0 (by norm_num) S6_A_0
  have h2 := all_take_step h1 (by norm_num) S6_A_2
  have h3 := all_take_step h2 (by norm_num) S6_A_4
  have h4 := all_take_step h3 (by norm_num) S6_A_6
  have h5 := all_take_step h4 (by norm_num) S6_A_14
  have h6 := all_take_step h5 (by norm_num) S6_A_46
  have h7 := all_take_step h6 (by norm_num) S6_A_79
  have h8 := all_take_step h7 (by norm_num) S6_A_111
  have h9 := all_take_step h8 (by norm_num) S6_A_142
  have h10 := all_take_step h9 (by norm_num) S6_A_175
  have h11 := all_take_step h10 (by norm_num) S6_A_207
  have h12 := all_take_step h11 (by norm_num) S6_A_240
  exact all_of_take h12 (by decide +kernel)

end PolygonLines.FL
