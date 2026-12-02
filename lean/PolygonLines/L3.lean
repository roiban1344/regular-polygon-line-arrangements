import PolygonLines.U3Data.CheckA
import PolygonLines.U3Data.CheckN0
import PolygonLines.U3Data.CheckN125
import PolygonLines.U3Data.CheckN250
import PolygonLines.U3Data.CheckN375
import PolygonLines.U3Data.Pairs
import PolygonLines.U3Data.Isos
import PolygonLines.U3Data.Leaves
import PolygonLines.U3Data.CntData

/-!
# The number of concurrent nested triples

**Theorem** (`card_Lset3_eq`). For `n > 0`, the number of nested lists of three lines read from `0`
whose lines have a common point is the closed formula `unionFn U3u U3es U3is n`.
-/

namespace PolygonLines.FL

open PolygonLines S3

lemma U3_m : U3u.C.length = 498 := by decide +kernel

theorem U3_notSup : ∀ i < U3u.C.length, checkNotSup U3u i (i + 1) = true := by
  intro i hi
  rw [U3_m] at hi
  rcases Nat.lt_or_ge i 125 with h | h
  · exact notSup_of_range U3_N_0 (Nat.zero_le _) h
  rcases Nat.lt_or_ge i 250 with h' | h'
  · exact notSup_of_range U3_N_125 h h'
  rcases Nat.lt_or_ge i 375 with h'' | h''
  · exact notSup_of_range U3_N_250 h' h''
  · exact notSup_of_range U3_N_375 h'' hi

/-- The Möbius data of the union of the pieces of three lines. -/
theorem U3_HM : MobiusData U3u.d U3u.W U3u.C.length (leB U3u.C) (fun j => U3u.coef.getD j 0) U3u.Q
    U3u.iso.length (fun n p => ∃ F ∈ U3, OnFlat F n p) :=
  mobiusData_of_checks2 (by decide) U3_elems U3_sup U3_mob U3_notSup U3_pairs U3_iso
    U3_isoSorted U3_lens'.1 U3_lens'.2 U3_leafPass U3_cover

/-- **The number of concurrent nested triples.** -/
theorem card_Lset3_eq {n : ℕ} (hn : 0 < n) : ((Lset n 3).card : ℤ) = unionFn U3u U3es U3is n := by
  rw [card_Lset3 hn, ← card_union_eq_of (by decide) (by decide) U3_elems U3_mob U3_iso U3_HM U3_lens.1
    U3_lens.2 U3_C U3_Q hn]
  exact_mod_cast card_filter_congr' (fun p _ => conc3_iff n p)

end PolygonLines.FL
