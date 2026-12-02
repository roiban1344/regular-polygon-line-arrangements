import PolygonLines.U5Data.CheckA
import PolygonLines.U5Data.CntData
import PolygonLines.U5Data.Src
import PolygonLines.U5Data.CheckI0
import PolygonLines.U5Data.Leaf0
import PolygonLines.U5Data.Leaf50
import PolygonLines.U5Data.Leaf100
import PolygonLines.U5Data.Leaf150
import PolygonLines.U5Data.Leaf200
import PolygonLines.U5Data.Leaf250
import PolygonLines.U5Data.Leaf300

/-! The union of step 5: the Möbius data. -/

namespace PolygonLines.FL

theorem U5_iso : ∀ q < U5u.iso.length, checkIso U5u q (q + 1) = true := by
  intro q hq
  rw [show U5u.iso.length = 254 by decide +kernel] at hq
  exact iso_of_range U5_I_0 (Nat.zero_le _) hq

theorem U5_notSup : ∀ i < U5u.C.length, checkNotSup U5u i (i + 1) = true := by
  intro i hi
  exact notSup_of_range U5_N (Nat.zero_le _) (by simpa [show U5u.C.length = 10 by decide +kernel] using hi)

theorem U5_pairs : ∀ i < U5u.C.length, checkPairs U5u i (i + 1) = true := by
  intro i hi
  exact pairs_of_range U5_P (Nat.zero_le _) (by simpa [show U5u.C.length = 10 by decide +kernel] using hi)

theorem U5_leafPass : (U5leaves.zip (U5tgt.zip U5src)).all (leafOK2 U5u) = true := by
  have h0 := all_take_zero (U5leaves.zip (U5tgt.zip U5src)) (leafOK2 U5u)
  have h1 := all_take_step h0 (by norm_num) U5_LZ_0
  have h2 := all_take_step h1 (by norm_num) U5_LZ_50
  have h3 := all_take_step h2 (by norm_num) U5_LZ_100
  have h4 := all_take_step h3 (by norm_num) U5_LZ_150
  have h5 := all_take_step h4 (by norm_num) U5_LZ_200
  have h6 := all_take_step h5 (by norm_num) U5_LZ_250
  have h7 := all_take_step h6 (by norm_num) U5_LZ_300
  exact all_of_take h7 (by simp only [List.length_zip, U5_lens'.1, U5_lens'.2]; decide +kernel)

theorem U5_HM : MobiusData U5u.d U5u.W U5u.C.length (leB U5u.C) (fun j => U5u.coef.getD j 0)
    U5u.Q U5u.iso.length (fun n p => ∃ F ∈ U5leaves, OnFlat F n p) :=
  mobiusData_of_checks2 (by decide) U5_elems U5_sup U5_mob U5_notSup U5_pairs U5_iso
    U5_isoSorted U5_lens'.1 U5_lens'.2 U5_leafPass U5_cover

end PolygonLines.FL
