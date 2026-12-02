import PolygonLines.S5Data.Check0
import PolygonLines.S5Data.Check2
import PolygonLines.S5Data.Check4
import PolygonLines.S5Data.Check6
import PolygonLines.S5Data.Check9
import PolygonLines.S5Data.Check11
import PolygonLines.S5Data.Check13
import PolygonLines.S5Data.Check16
import PolygonLines.S5Data.Check18
import PolygonLines.S5Data.Check20
import PolygonLines.S5Data.Check22
import PolygonLines.S5Data.Check24
import PolygonLines.S5Data.Check26
import PolygonLines.S5Data.Check28
import PolygonLines.S5Data.Check30
import PolygonLines.S5Data.Check32
import PolygonLines.S5Data.Check35
import PolygonLines.S5Data.Check38
import PolygonLines.S5Data.Check40
import PolygonLines.S5Data.Check42
import PolygonLines.S5Data.Check44
import PolygonLines.S5Data.Check47
import PolygonLines.S5Data.Check49
import PolygonLines.S5Data.Check52
import PolygonLines.S5Data.Check55
import PolygonLines.S5Data.Check58
import PolygonLines.S5Data.Check60
import PolygonLines.S5Data.Check63
import PolygonLines.S5Data.Check84
import PolygonLines.S5Data.Check123
import PolygonLines.S5Data.Check158
import PolygonLines.S5Data.Check192
import PolygonLines.S5Data.Check230
import PolygonLines.S5Data.Check268
import PolygonLines.S5Data.Check304
import PolygonLines.S5Data.Check339
import PolygonLines.S5Data.Check376
import PolygonLines.S5Data.Check415
import PolygonLines.S5Data.Check452
import PolygonLines.S5Data.Check488
import PolygonLines.S5Data.Check526
import PolygonLines.S5Data.Check562
import PolygonLines.S5Data.Check599
import PolygonLines.S5Data.Check636
import PolygonLines.S5Data.Check673
import PolygonLines.S5Data.Check710

/-! The checks of step 5. -/

namespace PolygonLines.FL

theorem S5_len : (covOf U4u U4es U4is).length = S5A.length := by decide +kernel

theorem S5_aOK : ((covOf U4u U4es U4is).zip S5A).all (fun x => aOK 5 SVG SVGT SV SVF SVFT (nonPts SV SVF) (pts SV SVF) x.1 x.2) = true := by
  have h0 := all_take_zero ((covOf U4u U4es U4is).zip S5A) (fun x => aOK 5 SVG SVGT SV SVF SVFT (nonPts SV SVF) (pts SV SVF) x.1 x.2)
  have h1 := all_take_step h0 (by norm_num) S5_A_0
  have h2 := all_take_step h1 (by norm_num) S5_A_2
  have h3 := all_take_step h2 (by norm_num) S5_A_4
  have h4 := all_take_step h3 (by norm_num) S5_A_6
  have h5 := all_take_step h4 (by norm_num) S5_A_9
  have h6 := all_take_step h5 (by norm_num) S5_A_11
  have h7 := all_take_step h6 (by norm_num) S5_A_13
  have h8 := all_take_step h7 (by norm_num) S5_A_16
  have h9 := all_take_step h8 (by norm_num) S5_A_18
  have h10 := all_take_step h9 (by norm_num) S5_A_20
  have h11 := all_take_step h10 (by norm_num) S5_A_22
  have h12 := all_take_step h11 (by norm_num) S5_A_24
  have h13 := all_take_step h12 (by norm_num) S5_A_26
  have h14 := all_take_step h13 (by norm_num) S5_A_28
  have h15 := all_take_step h14 (by norm_num) S5_A_30
  have h16 := all_take_step h15 (by norm_num) S5_A_32
  have h17 := all_take_step h16 (by norm_num) S5_A_35
  have h18 := all_take_step h17 (by norm_num) S5_A_38
  have h19 := all_take_step h18 (by norm_num) S5_A_40
  have h20 := all_take_step h19 (by norm_num) S5_A_42
  have h21 := all_take_step h20 (by norm_num) S5_A_44
  have h22 := all_take_step h21 (by norm_num) S5_A_47
  have h23 := all_take_step h22 (by norm_num) S5_A_49
  have h24 := all_take_step h23 (by norm_num) S5_A_52
  have h25 := all_take_step h24 (by norm_num) S5_A_55
  have h26 := all_take_step h25 (by norm_num) S5_A_58
  have h27 := all_take_step h26 (by norm_num) S5_A_60
  have h28 := all_take_step h27 (by norm_num) S5_A_63
  have h29 := all_take_step h28 (by norm_num) S5_A_84
  have h30 := all_take_step h29 (by norm_num) S5_A_123
  have h31 := all_take_step h30 (by norm_num) S5_A_158
  have h32 := all_take_step h31 (by norm_num) S5_A_192
  have h33 := all_take_step h32 (by norm_num) S5_A_230
  have h34 := all_take_step h33 (by norm_num) S5_A_268
  have h35 := all_take_step h34 (by norm_num) S5_A_304
  have h36 := all_take_step h35 (by norm_num) S5_A_339
  have h37 := all_take_step h36 (by norm_num) S5_A_376
  have h38 := all_take_step h37 (by norm_num) S5_A_415
  have h39 := all_take_step h38 (by norm_num) S5_A_452
  have h40 := all_take_step h39 (by norm_num) S5_A_488
  have h41 := all_take_step h40 (by norm_num) S5_A_526
  have h42 := all_take_step h41 (by norm_num) S5_A_562
  have h43 := all_take_step h42 (by norm_num) S5_A_599
  have h44 := all_take_step h43 (by norm_num) S5_A_636
  have h45 := all_take_step h44 (by norm_num) S5_A_673
  have h46 := all_take_step h45 (by norm_num) S5_A_710
  exact all_of_take h46 (by decide +kernel)

end PolygonLines.FL
