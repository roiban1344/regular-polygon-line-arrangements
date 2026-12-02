import PolygonLines.U4Data.CheckA
import PolygonLines.U4Data.CntData
import PolygonLines.U4Data.Src
import PolygonLines.U4Data.CheckI0
import PolygonLines.U4Data.CheckI300
import PolygonLines.U4Data.CheckI600
import PolygonLines.U4Data.Leaf0
import PolygonLines.U4Data.Leaf150
import PolygonLines.U4Data.Leaf300
import PolygonLines.U4Data.Leaf450
import PolygonLines.U4Data.Leaf600
import PolygonLines.U4Data.Leaf750
import PolygonLines.U4Data.Leaf900
import PolygonLines.U4Data.Leaf1050

/-! The union of step 4: the Möbius data. -/

namespace PolygonLines.FL

theorem U4_iso : ∀ q < U4u.iso.length, checkIso U4u q (q + 1) = true := by
  intro q hq
  rw [show U4u.iso.length = 670 by decide +kernel] at hq
  rcases Nat.lt_or_ge q 300 with h | h0
  · exact iso_of_range U4_I_0 (Nat.zero_le _) h
  rcases Nat.lt_or_ge q 600 with h | h1
  · exact iso_of_range U4_I_300 h0 h
  exact iso_of_range U4_I_600 h1 hq

theorem U4_notSup : ∀ i < U4u.C.length, checkNotSup U4u i (i + 1) = true := by
  intro i hi
  exact notSup_of_range U4_N (Nat.zero_le _) (by simpa [show U4u.C.length = 78 by decide +kernel] using hi)

theorem U4_pairs : ∀ i < U4u.C.length, checkPairs U4u i (i + 1) = true := by
  intro i hi
  exact pairs_of_range U4_P (Nat.zero_le _) (by simpa [show U4u.C.length = 78 by decide +kernel] using hi)

theorem U4_leafPass : (U4leaves.zip (U4tgt.zip U4src)).all (leafOK2 U4u) = true := by
  have h0 := all_take_zero (U4leaves.zip (U4tgt.zip U4src)) (leafOK2 U4u)
  have h1 := all_take_step h0 (by norm_num) U4_LZ_0
  have h2 := all_take_step h1 (by norm_num) U4_LZ_150
  have h3 := all_take_step h2 (by norm_num) U4_LZ_300
  have h4 := all_take_step h3 (by norm_num) U4_LZ_450
  have h5 := all_take_step h4 (by norm_num) U4_LZ_600
  have h6 := all_take_step h5 (by norm_num) U4_LZ_750
  have h7 := all_take_step h6 (by norm_num) U4_LZ_900
  have h8 := all_take_step h7 (by norm_num) U4_LZ_1050
  exact all_of_take h8 (by simp only [List.length_zip, U4_lens'.1, U4_lens'.2]; decide +kernel)

theorem U4_HM : MobiusData U4u.d U4u.W U4u.C.length (leB U4u.C) (fun j => U4u.coef.getD j 0)
    U4u.Q U4u.iso.length (fun n p => ∃ F ∈ U4leaves, OnFlat F n p) :=
  mobiusData_of_checks2 (by decide) U4_elems U4_sup U4_mob U4_notSup U4_pairs U4_iso
    U4_isoSorted U4_lens'.1 U4_lens'.2 U4_leafPass U4_cover

end PolygonLines.FL
