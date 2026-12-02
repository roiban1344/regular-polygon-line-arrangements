import PolygonLines.U3Data.CntCkC0
import PolygonLines.U3Data.CntCkC60
import PolygonLines.U3Data.CntCkC120
import PolygonLines.U3Data.CntCkC180
import PolygonLines.U3Data.CntCkC240
import PolygonLines.U3Data.CntCkC300
import PolygonLines.U3Data.CntCkC360
import PolygonLines.U3Data.CntCkC420
import PolygonLines.U3Data.CntCkC480
import PolygonLines.U3Data.CntCkI0
import PolygonLines.U3Data.CntCkI400
import PolygonLines.U3Data.CntCkI800
import PolygonLines.U3Data.CntCkI1200
import PolygonLines.U3Data.CntCkI1600
import PolygonLines.U3Data.CntCkI2000

/-! The checks of the counting data of U3. -/

namespace PolygonLines.FL

theorem U3_lens : U3es.length = U3u.C.length ∧ U3is.length = U3u.iso.length := by decide +kernel

theorem U3_coefl : U3u.coef.length = U3u.C.length := by decide +kernel

theorem U3_passC : ((U3u.C.zip U3u.coef).zip U3es).all (cntPass U3u (U3H)) = true := by
  have h0 := all_take_zero ((U3u.C.zip U3u.coef).zip U3es) (cntPass U3u (U3H))
  have h1 := all_take_step h0 (by norm_num) U3_cntC_0
  have h2 := all_take_step h1 (by norm_num) U3_cntC_60
  have h3 := all_take_step h2 (by norm_num) U3_cntC_120
  have h4 := all_take_step h3 (by norm_num) U3_cntC_180
  have h5 := all_take_step h4 (by norm_num) U3_cntC_240
  have h6 := all_take_step h5 (by norm_num) U3_cntC_300
  have h7 := all_take_step h6 (by norm_num) U3_cntC_360
  have h8 := all_take_step h7 (by norm_num) U3_cntC_420
  have h9 := all_take_step h8 (by norm_num) U3_cntC_480
  exact all_of_take h9 (by decide +kernel)

theorem U3_passI : (U3u.iso.zip U3is).all (cntIsoPass U3u (U3H)) = true := by
  have h0 := all_take_zero (U3u.iso.zip U3is) (cntIsoPass U3u (U3H))
  have h1 := all_take_step h0 (by norm_num) U3_cntI_0
  have h2 := all_take_step h1 (by norm_num) U3_cntI_400
  have h3 := all_take_step h2 (by norm_num) U3_cntI_800
  have h4 := all_take_step h3 (by norm_num) U3_cntI_1200
  have h5 := all_take_step h4 (by norm_num) U3_cntI_1600
  have h6 := all_take_step h5 (by norm_num) U3_cntI_2000
  exact all_of_take h6 (by decide +kernel)

theorem U3_C : ∀ i < U3u.C.length, checkCnt U3u.d (U3H) (U3u.C.getD i CElem.dflt)
    (U3u.coef.getD i 0) (U3es.getD i default) = true :=
  cnt_of_pass U3_lens.1 U3_coefl U3_passC

theorem U3_Q : ∀ q < U3u.iso.length, checkCntIso U3u.d (U3H) (U3u.iso.getD q ([], 1, 0, []))
    (U3is.getD q default) = true :=
  cntIso_of_pass U3_lens.2 U3_passI

end PolygonLines.FL
