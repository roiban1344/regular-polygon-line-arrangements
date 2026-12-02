import PolygonLines.U7Data.CheckA
import PolygonLines.U7Data.CntData
import PolygonLines.U7Data.Src
import PolygonLines.U7Data.CheckI0
import PolygonLines.U7Data.Leaf0

/-! The union of step 7: the Möbius data. -/

namespace PolygonLines.FL

theorem U7_iso : ∀ q < U7u.iso.length, checkIso U7u q (q + 1) = true := by
  intro q hq
  rw [show U7u.iso.length = 10 by decide +kernel] at hq
  exact iso_of_range U7_I_0 (Nat.zero_le _) hq

theorem U7_notSup : ∀ i < U7u.C.length, checkNotSup U7u i (i + 1) = true := by
  intro i hi
  exact notSup_of_range U7_N (Nat.zero_le _) (by simpa [show U7u.C.length = 0 by decide +kernel] using hi)

theorem U7_pairs : ∀ i < U7u.C.length, checkPairs U7u i (i + 1) = true := by
  intro i hi
  exact pairs_of_range U7_P (Nat.zero_le _) (by simpa [show U7u.C.length = 0 by decide +kernel] using hi)

theorem U7_leafPass : (U7leaves.zip (U7tgt.zip U7src)).all (leafOK2 U7u) = true := by
  have h0 := all_take_zero (U7leaves.zip (U7tgt.zip U7src)) (leafOK2 U7u)
  have h1 := all_take_step h0 (by norm_num) U7_LZ_0
  exact all_of_take h1 (by simp only [List.length_zip, U7_lens'.1, U7_lens'.2]; decide +kernel)

theorem U7_HM : MobiusData U7u.d U7u.W U7u.C.length (leB U7u.C) (fun j => U7u.coef.getD j 0)
    U7u.Q U7u.iso.length (fun n p => ∃ F ∈ U7leaves, OnFlat F n p) :=
  mobiusData_of_checks2 (by decide) U7_elems U7_sup U7_mob U7_notSup U7_pairs U7_iso
    U7_isoSorted U7_lens'.1 U7_lens'.2 U7_leafPass U7_cover

end PolygonLines.FL
