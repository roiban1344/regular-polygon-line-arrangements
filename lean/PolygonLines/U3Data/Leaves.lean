import PolygonLines.U3Data.Leaf0
import PolygonLines.U3Data.Leaf75
import PolygonLines.U3Data.Leaf150
import PolygonLines.U3Data.Leaf225
import PolygonLines.U3Data.Leaf300
import PolygonLines.U3Data.Leaf375
import PolygonLines.U3Data.Leaf450
import PolygonLines.U3Data.Leaf525
import PolygonLines.U3Data.Leaf600
import PolygonLines.U3Data.Leaf675
import PolygonLines.U3Data.Leaf750
import PolygonLines.U3Data.Leaf825
import PolygonLines.U3Data.Leaf900
import PolygonLines.U3Data.Leaf975
import PolygonLines.U3Data.Leaf1050
import PolygonLines.U3Data.Leaf1125
import PolygonLines.U3Data.Leaf1200
import PolygonLines.U3Data.Leaf1275
import PolygonLines.U3Data.Leaf1350
import PolygonLines.U3Data.Leaf1425
import PolygonLines.U3Data.Leaf1500
import PolygonLines.U3Data.Leaf1575
import PolygonLines.U3Data.Leaf1650
import PolygonLines.U3Data.Leaf1725
import PolygonLines.U3Data.Leaf1800
import PolygonLines.U3Data.Leaf1875
import PolygonLines.U3Data.Leaf1950
import PolygonLines.U3Data.Leaf2025
import PolygonLines.U3Data.Leaf2100
import PolygonLines.U3Data.Leaf2175
import PolygonLines.U3Data.Leaf2250
import PolygonLines.U3Data.Leaf2325
import PolygonLines.U3Data.Leaf2400
import PolygonLines.U3Data.Leaf2475
import PolygonLines.U3Data.Leaf2550
import PolygonLines.U3Data.Leaf2625
import PolygonLines.U3Data.Leaf2700
import PolygonLines.U3Data.Leaf2775
import PolygonLines.U3Data.Leaf2850
import PolygonLines.U3Data.Leaf2925
import PolygonLines.U3Data.Leaf3000
import PolygonLines.U3Data.Leaf3075
import PolygonLines.U3Data.Leaf3150
import PolygonLines.U3Data.Leaf3225
import PolygonLines.U3Data.Leaf3300

/-! The leaf checks of the union of the pieces of three lines, combined. -/

namespace PolygonLines.FL

theorem U3_leafPass : (S3.U3.zip (U3tgt.zip U3src)).all (leafOK2 U3u) = true := by
  have h0 := all_take_zero (S3.U3.zip (U3tgt.zip U3src)) (leafOK2 U3u)
  have h1 := all_take_step h0 (by norm_num) U3_LZ_0
  have h2 := all_take_step h1 (by norm_num) U3_LZ_75
  have h3 := all_take_step h2 (by norm_num) U3_LZ_150
  have h4 := all_take_step h3 (by norm_num) U3_LZ_225
  have h5 := all_take_step h4 (by norm_num) U3_LZ_300
  have h6 := all_take_step h5 (by norm_num) U3_LZ_375
  have h7 := all_take_step h6 (by norm_num) U3_LZ_450
  have h8 := all_take_step h7 (by norm_num) U3_LZ_525
  have h9 := all_take_step h8 (by norm_num) U3_LZ_600
  have h10 := all_take_step h9 (by norm_num) U3_LZ_675
  have h11 := all_take_step h10 (by norm_num) U3_LZ_750
  have h12 := all_take_step h11 (by norm_num) U3_LZ_825
  have h13 := all_take_step h12 (by norm_num) U3_LZ_900
  have h14 := all_take_step h13 (by norm_num) U3_LZ_975
  have h15 := all_take_step h14 (by norm_num) U3_LZ_1050
  have h16 := all_take_step h15 (by norm_num) U3_LZ_1125
  have h17 := all_take_step h16 (by norm_num) U3_LZ_1200
  have h18 := all_take_step h17 (by norm_num) U3_LZ_1275
  have h19 := all_take_step h18 (by norm_num) U3_LZ_1350
  have h20 := all_take_step h19 (by norm_num) U3_LZ_1425
  have h21 := all_take_step h20 (by norm_num) U3_LZ_1500
  have h22 := all_take_step h21 (by norm_num) U3_LZ_1575
  have h23 := all_take_step h22 (by norm_num) U3_LZ_1650
  have h24 := all_take_step h23 (by norm_num) U3_LZ_1725
  have h25 := all_take_step h24 (by norm_num) U3_LZ_1800
  have h26 := all_take_step h25 (by norm_num) U3_LZ_1875
  have h27 := all_take_step h26 (by norm_num) U3_LZ_1950
  have h28 := all_take_step h27 (by norm_num) U3_LZ_2025
  have h29 := all_take_step h28 (by norm_num) U3_LZ_2100
  have h30 := all_take_step h29 (by norm_num) U3_LZ_2175
  have h31 := all_take_step h30 (by norm_num) U3_LZ_2250
  have h32 := all_take_step h31 (by norm_num) U3_LZ_2325
  have h33 := all_take_step h32 (by norm_num) U3_LZ_2400
  have h34 := all_take_step h33 (by norm_num) U3_LZ_2475
  have h35 := all_take_step h34 (by norm_num) U3_LZ_2550
  have h36 := all_take_step h35 (by norm_num) U3_LZ_2625
  have h37 := all_take_step h36 (by norm_num) U3_LZ_2700
  have h38 := all_take_step h37 (by norm_num) U3_LZ_2775
  have h39 := all_take_step h38 (by norm_num) U3_LZ_2850
  have h40 := all_take_step h39 (by norm_num) U3_LZ_2925
  have h41 := all_take_step h40 (by norm_num) U3_LZ_3000
  have h42 := all_take_step h41 (by norm_num) U3_LZ_3075
  have h43 := all_take_step h42 (by norm_num) U3_LZ_3150
  have h44 := all_take_step h43 (by norm_num) U3_LZ_3225
  have h45 := all_take_step h44 (by norm_num) U3_LZ_3300
  exact all_of_take h45 (by simp only [List.length_zip, U3_lens'.1, U3_lens'.2]; decide +kernel)

end PolygonLines.FL
