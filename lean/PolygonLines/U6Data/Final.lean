import PolygonLines.U6Data.CheckA
import PolygonLines.U6Data.CntData
import PolygonLines.U6Data.Src
import PolygonLines.U6Data.CheckI0
import PolygonLines.U6Data.Leaf0
import PolygonLines.U6Data.Leaf50

/-! The union of step 6: the Möbius data. -/

namespace PolygonLines.FL

theorem U6_iso : ∀ q < U6u.iso.length, checkIso U6u q (q + 1) = true := by
  intro q hq
  rw [show U6u.iso.length = 70 by decide +kernel] at hq
  exact iso_of_range U6_I_0 (Nat.zero_le _) hq

theorem U6_notSup : ∀ i < U6u.C.length, checkNotSup U6u i (i + 1) = true := by
  intro i hi
  exact notSup_of_range U6_N (Nat.zero_le _) (by simpa [show U6u.C.length = 0 by decide +kernel] using hi)

theorem U6_pairs : ∀ i < U6u.C.length, checkPairs U6u i (i + 1) = true := by
  intro i hi
  exact pairs_of_range U6_P (Nat.zero_le _) (by simpa [show U6u.C.length = 0 by decide +kernel] using hi)

theorem U6_leafPass : (U6leaves.zip (U6tgt.zip U6src)).all (leafOK2 U6u) = true := by
  have h0 := all_take_zero (U6leaves.zip (U6tgt.zip U6src)) (leafOK2 U6u)
  have h1 := all_take_step h0 (by norm_num) U6_LZ_0
  have h2 := all_take_step h1 (by norm_num) U6_LZ_50
  exact all_of_take h2 (by simp only [List.length_zip, U6_lens'.1, U6_lens'.2]; decide +kernel)

theorem U6_HM : MobiusData U6u.d U6u.W U6u.C.length (leB U6u.C) (fun j => U6u.coef.getD j 0)
    U6u.Q U6u.iso.length (fun n p => ∃ F ∈ U6leaves, OnFlat F n p) :=
  mobiusData_of_checks2 (by decide) U6_elems U6_sup U6_mob U6_notSup U6_pairs U6_iso
    U6_isoSorted U6_lens'.1 U6_lens'.2 U6_leafPass U6_cover

end PolygonLines.FL
