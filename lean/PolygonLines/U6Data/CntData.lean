import PolygonLines.U6Data.CntCkC0
import PolygonLines.U6Data.CntCkI0

/-! The checks of the counting data of U6. -/

namespace PolygonLines.FL

theorem U6_lens : U6es.length = U6u.C.length ∧ U6is.length = U6u.iso.length := by decide +kernel

theorem U6_coefl : U6u.coef.length = U6u.C.length := by decide +kernel

theorem U6_passC : ((U6u.C.zip U6u.coef).zip U6es).all (cntPass U6u (hRow 11)) = true := by
  have h0 := all_take_zero ((U6u.C.zip U6u.coef).zip U6es) (cntPass U6u (hRow 11))
  have h1 := all_take_step h0 (by norm_num) U6_cntC_0
  exact all_of_take h1 (by decide +kernel)

theorem U6_passI : (U6u.iso.zip U6is).all (cntIsoPass U6u (hRow 11)) = true := by
  have h0 := all_take_zero (U6u.iso.zip U6is) (cntIsoPass U6u (hRow 11))
  have h1 := all_take_step h0 (by norm_num) U6_cntI_0
  exact all_of_take h1 (by decide +kernel)

theorem U6_C : ∀ i < U6u.C.length, checkCnt U6u.d (hRow 11) (U6u.C.getD i CElem.dflt)
    (U6u.coef.getD i 0) (U6es.getD i default) = true :=
  cnt_of_pass U6_lens.1 U6_coefl U6_passC

theorem U6_Q : ∀ q < U6u.iso.length, checkCntIso U6u.d (hRow 11) (U6u.iso.getD q ([], 1, 0, []))
    (U6is.getD q default) = true :=
  cntIso_of_pass U6_lens.2 U6_passI

end PolygonLines.FL
