import PolygonLines.S7Data.Check0
import PolygonLines.S7Data.Check29
import PolygonLines.S7Data.Check58

/-! The checks of step 7. -/

namespace PolygonLines.FL

theorem S7_len : (covOf U6u U6es U6is).length = S7A.length := by decide +kernel

theorem S7_aOK : ((covOf U6u U6es U6is).zip S7A).all (fun x => aOK 7 SVG SVGT SV SVF SVFT (nonPts SV SVF) (pts SV SVF) x.1 x.2) = true := by
  have h0 := all_take_zero ((covOf U6u U6es U6is).zip S7A) (fun x => aOK 7 SVG SVGT SV SVF SVFT (nonPts SV SVF) (pts SV SVF) x.1 x.2)
  have h1 := all_take_step h0 (by norm_num) S7_A_0
  have h2 := all_take_step h1 (by norm_num) S7_A_29
  have h3 := all_take_step h2 (by norm_num) S7_A_58
  exact all_of_take h3 (by decide +kernel)

end PolygonLines.FL
