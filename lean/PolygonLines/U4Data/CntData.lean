import PolygonLines.U4Data.CntCkC0
import PolygonLines.U4Data.CntCkC60
import PolygonLines.U4Data.CntCkI0
import PolygonLines.U4Data.CntCkI400

/-! The checks of the counting data of U4. -/

namespace PolygonLines.FL

theorem U4_lens : U4es.length = U4u.C.length ∧ U4is.length = U4u.iso.length := by decide +kernel

theorem U4_coefl : U4u.coef.length = U4u.C.length := by decide +kernel

theorem U4_passC : ((U4u.C.zip U4u.coef).zip U4es).all (cntPass U4u (hRow 7)) = true := by
  have h0 := all_take_zero ((U4u.C.zip U4u.coef).zip U4es) (cntPass U4u (hRow 7))
  have h1 := all_take_step h0 (by norm_num) U4_cntC_0
  have h2 := all_take_step h1 (by norm_num) U4_cntC_60
  exact all_of_take h2 (by decide +kernel)

theorem U4_passI : (U4u.iso.zip U4is).all (cntIsoPass U4u (hRow 7)) = true := by
  have h0 := all_take_zero (U4u.iso.zip U4is) (cntIsoPass U4u (hRow 7))
  have h1 := all_take_step h0 (by norm_num) U4_cntI_0
  have h2 := all_take_step h1 (by norm_num) U4_cntI_400
  exact all_of_take h2 (by decide +kernel)

theorem U4_C : ∀ i < U4u.C.length, checkCnt U4u.d (hRow 7) (U4u.C.getD i CElem.dflt)
    (U4u.coef.getD i 0) (U4es.getD i default) = true :=
  cnt_of_pass U4_lens.1 U4_coefl U4_passC

theorem U4_Q : ∀ q < U4u.iso.length, checkCntIso U4u.d (hRow 7) (U4u.iso.getD q ([], 1, 0, []))
    (U4is.getD q default) = true :=
  cntIso_of_pass U4_lens.2 U4_passI

end PolygonLines.FL
