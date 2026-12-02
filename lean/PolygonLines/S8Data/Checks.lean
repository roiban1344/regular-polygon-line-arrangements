import PolygonLines.S8Data.Check0

/-! The checks of step 8. -/

namespace PolygonLines.FL

theorem S8_len : (covOf U7u U7es U7is).length = S8A.length := by decide +kernel

theorem S8_aOK : ((covOf U7u U7es U7is).zip S8A).all (fun x => aOK 8 SVG SVGT SV SVF SVFT (nonPts SV SVF) (pts SV SVF) x.1 x.2) = true := by
  have h0 := all_take_zero ((covOf U7u U7es U7is).zip S8A) (fun x => aOK 8 SVG SVGT SV SVF SVFT (nonPts SV SVF) (pts SV SVF) x.1 x.2)
  have h1 := all_take_step h0 (by norm_num) S8_A_0
  exact all_of_take h1 (by decide +kernel)

end PolygonLines.FL
