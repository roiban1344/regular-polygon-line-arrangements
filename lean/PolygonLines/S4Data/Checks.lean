import PolygonLines.S4Data.Check0
import PolygonLines.S4Data.Check6
import PolygonLines.S4Data.Check10
import PolygonLines.S4Data.Check14
import PolygonLines.S4Data.Check18
import PolygonLines.S4Data.Check22
import PolygonLines.S4Data.Check26
import PolygonLines.S4Data.Check30
import PolygonLines.S4Data.Check34
import PolygonLines.S4Data.Check38
import PolygonLines.S4Data.Check42
import PolygonLines.S4Data.Check46
import PolygonLines.S4Data.Check50
import PolygonLines.S4Data.Check54
import PolygonLines.S4Data.Check58
import PolygonLines.S4Data.Check62
import PolygonLines.S4Data.Check66
import PolygonLines.S4Data.Check70
import PolygonLines.S4Data.Check74
import PolygonLines.S4Data.Check78
import PolygonLines.S4Data.Check82
import PolygonLines.S4Data.Check86
import PolygonLines.S4Data.Check90
import PolygonLines.S4Data.Check94
import PolygonLines.S4Data.Check98
import PolygonLines.S4Data.Check102
import PolygonLines.S4Data.Check106
import PolygonLines.S4Data.Check110
import PolygonLines.S4Data.Check114
import PolygonLines.S4Data.Check118
import PolygonLines.S4Data.Check122
import PolygonLines.S4Data.Check126
import PolygonLines.S4Data.Check130
import PolygonLines.S4Data.Check134
import PolygonLines.S4Data.Check138
import PolygonLines.S4Data.Check142
import PolygonLines.S4Data.Check146
import PolygonLines.S4Data.Check150
import PolygonLines.S4Data.Check154
import PolygonLines.S4Data.Check158
import PolygonLines.S4Data.Check162
import PolygonLines.S4Data.Check166
import PolygonLines.S4Data.Check170
import PolygonLines.S4Data.Check174
import PolygonLines.S4Data.Check178
import PolygonLines.S4Data.Check182
import PolygonLines.S4Data.Check186
import PolygonLines.S4Data.Check190
import PolygonLines.S4Data.Check194
import PolygonLines.S4Data.Check198
import PolygonLines.S4Data.Check202
import PolygonLines.S4Data.Check206
import PolygonLines.S4Data.Check210
import PolygonLines.S4Data.Check214
import PolygonLines.S4Data.Check218
import PolygonLines.S4Data.Check222
import PolygonLines.S4Data.Check226
import PolygonLines.S4Data.Check230
import PolygonLines.S4Data.Check234
import PolygonLines.S4Data.Check238
import PolygonLines.S4Data.Check242
import PolygonLines.S4Data.Check246
import PolygonLines.S4Data.Check250
import PolygonLines.S4Data.Check254
import PolygonLines.S4Data.Check258
import PolygonLines.S4Data.Check262
import PolygonLines.S4Data.Check266
import PolygonLines.S4Data.Check270
import PolygonLines.S4Data.Check274
import PolygonLines.S4Data.Check278
import PolygonLines.S4Data.Check282
import PolygonLines.S4Data.Check286
import PolygonLines.S4Data.Check290
import PolygonLines.S4Data.Check291
import PolygonLines.S4Data.Check292
import PolygonLines.S4Data.Check293
import PolygonLines.S4Data.Check294
import PolygonLines.S4Data.Check295
import PolygonLines.S4Data.Check296
import PolygonLines.S4Data.Check297
import PolygonLines.S4Data.Check298
import PolygonLines.S4Data.Check309
import PolygonLines.S4Data.Check344
import PolygonLines.S4Data.Check379
import PolygonLines.S4Data.Check414
import PolygonLines.S4Data.Check448
import PolygonLines.S4Data.Check483
import PolygonLines.S4Data.Check493
import PolygonLines.S4Data.Check514
import PolygonLines.S4Data.Check558
import PolygonLines.S4Data.Check602
import PolygonLines.S4Data.Check645
import PolygonLines.S4Data.Check688
import PolygonLines.S4Data.Check731
import PolygonLines.S4Data.Check772
import PolygonLines.S4Data.Check815
import PolygonLines.S4Data.Check858
import PolygonLines.S4Data.Check901
import PolygonLines.S4Data.Check945
import PolygonLines.S4Data.Check989
import PolygonLines.S4Data.Check1033
import PolygonLines.S4Data.Check1076
import PolygonLines.S4Data.Check1117
import PolygonLines.S4Data.Check1159
import PolygonLines.S4Data.Check1203
import PolygonLines.S4Data.Check1246
import PolygonLines.S4Data.Check1290
import PolygonLines.S4Data.Check1334
import PolygonLines.S4Data.Check1377
import PolygonLines.S4Data.Check1421
import PolygonLines.S4Data.Check1464
import PolygonLines.S4Data.Check1507
import PolygonLines.S4Data.Check1550
import PolygonLines.S4Data.Check1592
import PolygonLines.S4Data.Check1636
import PolygonLines.S4Data.Check1680
import PolygonLines.S4Data.Check1723
import PolygonLines.S4Data.Check1766
import PolygonLines.S4Data.Check1810
import PolygonLines.S4Data.Check1853
import PolygonLines.S4Data.Check1897
import PolygonLines.S4Data.Check1940
import PolygonLines.S4Data.Check1984
import PolygonLines.S4Data.Check2028
import PolygonLines.S4Data.Check2071
import PolygonLines.S4Data.Check2114
import PolygonLines.S4Data.Check2157
import PolygonLines.S4Data.Check2201
import PolygonLines.S4Data.Check2244
import PolygonLines.S4Data.Check2288
import PolygonLines.S4Data.Check2332
import PolygonLines.S4Data.Check2376
import PolygonLines.S4Data.Check2420
import PolygonLines.S4Data.Check2464
import PolygonLines.S4Data.Check2508
import PolygonLines.S4Data.Check2552
import PolygonLines.S4Data.Check2596
import PolygonLines.S4Data.Check2640

/-! The checks of step 4. -/

namespace PolygonLines.FL

theorem S4_len : (covOf U3u U3es U3is).length = S4A.length := by decide +kernel

theorem S4_aOK : ((covOf U3u U3es U3is).zip S4A).all (fun x => aOK 4 SVG SVGT SV SVF SVFT (nonPts SV SVF) (pts SV SVF) x.1 x.2) = true := by
  have h0 := all_take_zero ((covOf U3u U3es U3is).zip S4A) (fun x => aOK 4 SVG SVGT SV SVF SVFT (nonPts SV SVF) (pts SV SVF) x.1 x.2)
  have h1 := all_take_step h0 (by norm_num) S4_A_0
  have h2 := all_take_step h1 (by norm_num) S4_A_6
  have h3 := all_take_step h2 (by norm_num) S4_A_10
  have h4 := all_take_step h3 (by norm_num) S4_A_14
  have h5 := all_take_step h4 (by norm_num) S4_A_18
  have h6 := all_take_step h5 (by norm_num) S4_A_22
  have h7 := all_take_step h6 (by norm_num) S4_A_26
  have h8 := all_take_step h7 (by norm_num) S4_A_30
  have h9 := all_take_step h8 (by norm_num) S4_A_34
  have h10 := all_take_step h9 (by norm_num) S4_A_38
  have h11 := all_take_step h10 (by norm_num) S4_A_42
  have h12 := all_take_step h11 (by norm_num) S4_A_46
  have h13 := all_take_step h12 (by norm_num) S4_A_50
  have h14 := all_take_step h13 (by norm_num) S4_A_54
  have h15 := all_take_step h14 (by norm_num) S4_A_58
  have h16 := all_take_step h15 (by norm_num) S4_A_62
  have h17 := all_take_step h16 (by norm_num) S4_A_66
  have h18 := all_take_step h17 (by norm_num) S4_A_70
  have h19 := all_take_step h18 (by norm_num) S4_A_74
  have h20 := all_take_step h19 (by norm_num) S4_A_78
  have h21 := all_take_step h20 (by norm_num) S4_A_82
  have h22 := all_take_step h21 (by norm_num) S4_A_86
  have h23 := all_take_step h22 (by norm_num) S4_A_90
  have h24 := all_take_step h23 (by norm_num) S4_A_94
  have h25 := all_take_step h24 (by norm_num) S4_A_98
  have h26 := all_take_step h25 (by norm_num) S4_A_102
  have h27 := all_take_step h26 (by norm_num) S4_A_106
  have h28 := all_take_step h27 (by norm_num) S4_A_110
  have h29 := all_take_step h28 (by norm_num) S4_A_114
  have h30 := all_take_step h29 (by norm_num) S4_A_118
  have h31 := all_take_step h30 (by norm_num) S4_A_122
  have h32 := all_take_step h31 (by norm_num) S4_A_126
  have h33 := all_take_step h32 (by norm_num) S4_A_130
  have h34 := all_take_step h33 (by norm_num) S4_A_134
  have h35 := all_take_step h34 (by norm_num) S4_A_138
  have h36 := all_take_step h35 (by norm_num) S4_A_142
  have h37 := all_take_step h36 (by norm_num) S4_A_146
  have h38 := all_take_step h37 (by norm_num) S4_A_150
  have h39 := all_take_step h38 (by norm_num) S4_A_154
  have h40 := all_take_step h39 (by norm_num) S4_A_158
  have h41 := all_take_step h40 (by norm_num) S4_A_162
  have h42 := all_take_step h41 (by norm_num) S4_A_166
  have h43 := all_take_step h42 (by norm_num) S4_A_170
  have h44 := all_take_step h43 (by norm_num) S4_A_174
  have h45 := all_take_step h44 (by norm_num) S4_A_178
  have h46 := all_take_step h45 (by norm_num) S4_A_182
  have h47 := all_take_step h46 (by norm_num) S4_A_186
  have h48 := all_take_step h47 (by norm_num) S4_A_190
  have h49 := all_take_step h48 (by norm_num) S4_A_194
  have h50 := all_take_step h49 (by norm_num) S4_A_198
  have h51 := all_take_step h50 (by norm_num) S4_A_202
  have h52 := all_take_step h51 (by norm_num) S4_A_206
  have h53 := all_take_step h52 (by norm_num) S4_A_210
  have h54 := all_take_step h53 (by norm_num) S4_A_214
  have h55 := all_take_step h54 (by norm_num) S4_A_218
  have h56 := all_take_step h55 (by norm_num) S4_A_222
  have h57 := all_take_step h56 (by norm_num) S4_A_226
  have h58 := all_take_step h57 (by norm_num) S4_A_230
  have h59 := all_take_step h58 (by norm_num) S4_A_234
  have h60 := all_take_step h59 (by norm_num) S4_A_238
  have h61 := all_take_step h60 (by norm_num) S4_A_242
  have h62 := all_take_step h61 (by norm_num) S4_A_246
  have h63 := all_take_step h62 (by norm_num) S4_A_250
  have h64 := all_take_step h63 (by norm_num) S4_A_254
  have h65 := all_take_step h64 (by norm_num) S4_A_258
  have h66 := all_take_step h65 (by norm_num) S4_A_262
  have h67 := all_take_step h66 (by norm_num) S4_A_266
  have h68 := all_take_step h67 (by norm_num) S4_A_270
  have h69 := all_take_step h68 (by norm_num) S4_A_274
  have h70 := all_take_step h69 (by norm_num) S4_A_278
  have h71 := all_take_step h70 (by norm_num) S4_A_282
  have h72 := all_take_step h71 (by norm_num) S4_A_286
  have h73 := all_take_step h72 (by norm_num) S4_A_290
  have h74 := all_take_step h73 (by norm_num) S4_A_291
  have h75 := all_take_step h74 (by norm_num) S4_A_292
  have h76 := all_take_step h75 (by norm_num) S4_A_293
  have h77 := all_take_step h76 (by norm_num) S4_A_294
  have h78 := all_take_step h77 (by norm_num) S4_A_295
  have h79 := all_take_step h78 (by norm_num) S4_A_296
  have h80 := all_take_step h79 (by norm_num) S4_A_297
  have h81 := all_take_step h80 (by norm_num) S4_A_298
  have h82 := all_take_step h81 (by norm_num) S4_A_309
  have h83 := all_take_step h82 (by norm_num) S4_A_344
  have h84 := all_take_step h83 (by norm_num) S4_A_379
  have h85 := all_take_step h84 (by norm_num) S4_A_414
  have h86 := all_take_step h85 (by norm_num) S4_A_448
  have h87 := all_take_step h86 (by norm_num) S4_A_483
  have h88 := all_take_step h87 (by norm_num) S4_A_493
  have h89 := all_take_step h88 (by norm_num) S4_A_514
  have h90 := all_take_step h89 (by norm_num) S4_A_558
  have h91 := all_take_step h90 (by norm_num) S4_A_602
  have h92 := all_take_step h91 (by norm_num) S4_A_645
  have h93 := all_take_step h92 (by norm_num) S4_A_688
  have h94 := all_take_step h93 (by norm_num) S4_A_731
  have h95 := all_take_step h94 (by norm_num) S4_A_772
  have h96 := all_take_step h95 (by norm_num) S4_A_815
  have h97 := all_take_step h96 (by norm_num) S4_A_858
  have h98 := all_take_step h97 (by norm_num) S4_A_901
  have h99 := all_take_step h98 (by norm_num) S4_A_945
  have h100 := all_take_step h99 (by norm_num) S4_A_989
  have h101 := all_take_step h100 (by norm_num) S4_A_1033
  have h102 := all_take_step h101 (by norm_num) S4_A_1076
  have h103 := all_take_step h102 (by norm_num) S4_A_1117
  have h104 := all_take_step h103 (by norm_num) S4_A_1159
  have h105 := all_take_step h104 (by norm_num) S4_A_1203
  have h106 := all_take_step h105 (by norm_num) S4_A_1246
  have h107 := all_take_step h106 (by norm_num) S4_A_1290
  have h108 := all_take_step h107 (by norm_num) S4_A_1334
  have h109 := all_take_step h108 (by norm_num) S4_A_1377
  have h110 := all_take_step h109 (by norm_num) S4_A_1421
  have h111 := all_take_step h110 (by norm_num) S4_A_1464
  have h112 := all_take_step h111 (by norm_num) S4_A_1507
  have h113 := all_take_step h112 (by norm_num) S4_A_1550
  have h114 := all_take_step h113 (by norm_num) S4_A_1592
  have h115 := all_take_step h114 (by norm_num) S4_A_1636
  have h116 := all_take_step h115 (by norm_num) S4_A_1680
  have h117 := all_take_step h116 (by norm_num) S4_A_1723
  have h118 := all_take_step h117 (by norm_num) S4_A_1766
  have h119 := all_take_step h118 (by norm_num) S4_A_1810
  have h120 := all_take_step h119 (by norm_num) S4_A_1853
  have h121 := all_take_step h120 (by norm_num) S4_A_1897
  have h122 := all_take_step h121 (by norm_num) S4_A_1940
  have h123 := all_take_step h122 (by norm_num) S4_A_1984
  have h124 := all_take_step h123 (by norm_num) S4_A_2028
  have h125 := all_take_step h124 (by norm_num) S4_A_2071
  have h126 := all_take_step h125 (by norm_num) S4_A_2114
  have h127 := all_take_step h126 (by norm_num) S4_A_2157
  have h128 := all_take_step h127 (by norm_num) S4_A_2201
  have h129 := all_take_step h128 (by norm_num) S4_A_2244
  have h130 := all_take_step h129 (by norm_num) S4_A_2288
  have h131 := all_take_step h130 (by norm_num) S4_A_2332
  have h132 := all_take_step h131 (by norm_num) S4_A_2376
  have h133 := all_take_step h132 (by norm_num) S4_A_2420
  have h134 := all_take_step h133 (by norm_num) S4_A_2464
  have h135 := all_take_step h134 (by norm_num) S4_A_2508
  have h136 := all_take_step h135 (by norm_num) S4_A_2552
  have h137 := all_take_step h136 (by norm_num) S4_A_2596
  have h138 := all_take_step h137 (by norm_num) S4_A_2640
  exact all_of_take h138 (by decide +kernel)

end PolygonLines.FL
