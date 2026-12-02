import PolygonLines.U7Data.CntCkC0
import PolygonLines.U7Data.CntCkI0

/-! The checks of the counting data of U7. -/

namespace PolygonLines.FL

theorem U7_lens : U7es.length = U7u.C.length ∧ U7is.length = U7u.iso.length := by decide +kernel

theorem U7_coefl : U7u.coef.length = U7u.C.length := by decide +kernel

theorem U7_passC : ((U7u.C.zip U7u.coef).zip U7es).all (cntPass U7u (hRow 13)) = true := by
  have h0 := all_take_zero ((U7u.C.zip U7u.coef).zip U7es) (cntPass U7u (hRow 13))
  have h1 := all_take_step h0 (by norm_num) U7_cntC_0
  exact all_of_take h1 (by decide +kernel)

theorem U7_passI : (U7u.iso.zip U7is).all (cntIsoPass U7u (hRow 13)) = true := by
  have h0 := all_take_zero (U7u.iso.zip U7is) (cntIsoPass U7u (hRow 13))
  have h1 := all_take_step h0 (by norm_num) U7_cntI_0
  exact all_of_take h1 (by decide +kernel)

theorem U7_C : ∀ i < U7u.C.length, checkCnt U7u.d (hRow 13) (U7u.C.getD i CElem.dflt)
    (U7u.coef.getD i 0) (U7es.getD i default) = true :=
  cnt_of_pass U7_lens.1 U7_coefl U7_passC

theorem U7_Q : ∀ q < U7u.iso.length, checkCntIso U7u.d (hRow 13) (U7u.iso.getD q ([], 1, 0, []))
    (U7is.getD q default) = true :=
  cntIso_of_pass U7_lens.2 U7_passI

end PolygonLines.FL
