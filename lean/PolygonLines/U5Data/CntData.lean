import PolygonLines.U5Data.CntCkC0
import PolygonLines.U5Data.CntCkI0

/-! The checks of the counting data of U5. -/

namespace PolygonLines.FL

theorem U5_lens : U5es.length = U5u.C.length ∧ U5is.length = U5u.iso.length := by decide +kernel

theorem U5_coefl : U5u.coef.length = U5u.C.length := by decide +kernel

theorem U5_passC : ((U5u.C.zip U5u.coef).zip U5es).all (cntPass U5u (hRow 9)) = true := by
  have h0 := all_take_zero ((U5u.C.zip U5u.coef).zip U5es) (cntPass U5u (hRow 9))
  have h1 := all_take_step h0 (by norm_num) U5_cntC_0
  exact all_of_take h1 (by decide +kernel)

theorem U5_passI : (U5u.iso.zip U5is).all (cntIsoPass U5u (hRow 9)) = true := by
  have h0 := all_take_zero (U5u.iso.zip U5is) (cntIsoPass U5u (hRow 9))
  have h1 := all_take_step h0 (by norm_num) U5_cntI_0
  exact all_of_take h1 (by decide +kernel)

theorem U5_C : ∀ i < U5u.C.length, checkCnt U5u.d (hRow 9) (U5u.C.getD i CElem.dflt)
    (U5u.coef.getD i 0) (U5es.getD i default) = true :=
  cnt_of_pass U5_lens.1 U5_coefl U5_passC

theorem U5_Q : ∀ q < U5u.iso.length, checkCntIso U5u.d (hRow 9) (U5u.iso.getD q ([], 1, 0, []))
    (U5is.getD q default) = true :=
  cntIso_of_pass U5_lens.2 U5_passI

end PolygonLines.FL
