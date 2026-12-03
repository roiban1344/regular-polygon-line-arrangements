import PolygonLines.XK
import PolygonLines.MainProof
import PolygonLines.ExteriorStatement

/-!
# Parts (2) and (3) of the main theorem of Paper I

`exteriorStatement`: the counts outside the circle are the formulas of Paper I, written as in the
paper (`X`, `xk`). It is `card_extPoints_formula` and `card_xk_formula` with the coefficient lists
expanded, together with `card_Lset_ge8` for `k ≥ 8`.
-/

namespace PolygonLines

open FL Finset

lemma ncard_chordsThrough (n : ℕ) (z : ℂ) : (chordsThrough n z).ncard = (through n z).card := by
  classical
  have hinj : Function.Injective (fun c : Chord n => ((c.1.1 : ℕ), (c.1.2 : ℕ))) := by
    intro c d h
    simp only [Prod.mk.injEq] at h
    exact Subtype.ext (Prod.ext (Fin.ext h.1) (Fin.ext h.2))
  have himg : (fun c : Chord n => ((c.1.1 : ℕ), (c.1.2 : ℕ))) '' chordsThrough n z = ↑(through n z) := by
    ext p
    simp only [Set.mem_image, mem_coe]
    constructor
    · rintro ⟨c, hc, rfl⟩
      exact mem_through.mpr ⟨chord_mem_pairs c, hc⟩
    · intro hp
      obtain ⟨hp1, hp2⟩ := mem_through.mp hp
      rw [mem_pairs] at hp1
      exact ⟨⟨(⟨p.1, hp1.1⟩, ⟨p.2, hp1.2.1⟩), hp1.2.2⟩, hp2, rfl⟩
  rw [← Set.ncard_image_of_injective _ hinj, himg, Set.ncard_coe_finset]

lemma extPointsOn_eq (n k : ℕ) : extPointsOn n k = ↑(xkSet n k) := by
  classical
  ext z
  simp only [extPointsOn, Set.mem_ofPred_eq, extPoints_eq, mem_coe, ncard_chordsThrough, xkSet, mem_filter]

lemma xkSet_eq_empty {n k : ℕ} (hn : 0 < n) (hk : 8 ≤ k) : xkSet n k = ∅ := by
  classical
  rw [eq_empty_iff_forall_notMem]
  intro z hz
  simp only [xkSet, mem_filter] at hz
  obtain ⟨hzE, hzk⟩ := hz
  obtain ⟨hz1, -⟩ := mem_Efin.mp hzE
  obtain ⟨T, hT, hTc⟩ := exists_subset_card_eq (show 8 ≤ (through n z).card by omega)
  have hTb : T ∈ bset n 8 := mem_bset.mpr ⟨fun p hp => (mem_through.mp (hT hp)).1, hTc,
    z, hz1, fun p hp => (mem_through.mp (hT hp)).2⟩
  have h2 := two_mul_b hn (show 2 ≤ 8 by norm_num)
  rw [card_Lset_ge8 hn le_rfl, mul_zero] at h2
  have : (bset n 8).card = 0 := by omega
  rw [card_eq_zero] at this
  rw [this] at hTb
  exact absurd hTb (notMem_empty _)

lemma cast_tgt (cs : List ℤ) (n : ℕ) : ((tgt cs n : ℤ) : ℚ) =
    n * (cs.getD 0 0 * (n : ℚ) ^ 3 + cs.getD 1 0 * (n : ℚ) ^ 2 + cs.getD 2 0 * n + cs.getD 3 0 +
      cs.getD 4 0 * n * δ 6 n + cs.getD 5 0 * δ 4 n + cs.getD 6 0 * δ 6 n + cs.getD 7 0 * δ 12 n +
      cs.getD 8 0 * δ 18 n + cs.getD 9 0 * δ 24 n + cs.getD 10 0 * δ 30 n + cs.getD 11 0 * δ 42 n +
      cs.getD 12 0 * δ 60 n + cs.getD 13 0 * δ 84 n + cs.getD 14 0 * δ 90 n + cs.getD 15 0 * δ 120 n +
      cs.getD 16 0 * δ 210 n) := by
  simp only [tgt, List.range_succ, List.range_zero, List.nil_append, List.map_append, List.map_cons,
    List.map_nil, List.sum_append, List.sum_cons, List.sum_nil, mList, List.getD_cons_zero,
    List.getD_cons_succ]
  push_cast [dZ_eq]
  ring

/-- **Parts (2) and (3) of the main theorem of Paper I.** -/
theorem exteriorStatement : ExteriorStatement := by
  intro n hn he
  have hn2 : 2 ≤ n := by omega
  have hn0 : 0 < n := by omega
  have hc : ∀ k, ((extPointsOn n k).ncard : ℚ) = (xkSet n k).card := by
    intro k; rw [extPointsOn_eq, Set.ncard_coe_finset]
  refine ⟨?_, ?_, ?_⟩
  · have h := card_extPoints_formula hn2 he
    have hq : (24 : ℚ) * (extPoints n).ncard = ((tgt identX.cs n : ℤ) : ℚ) := by exact_mod_cast h
    rw [cast_tgt] at hq
    simp only [identX, List.getD_cons_zero, List.getD_cons_succ] at hq
    unfold X
    push_cast at hq
    linear_combination hq / 24
  · intro k hk
    rw [hc]
    rcases Nat.lt_or_ge k 8 with h8 | h8
    · have h := card_xk_formula hn2 he (by omega : 2 ≤ k) (by omega : k ≤ 7)
      have hq : (48 : ℚ) * (xkSet n k).card = ((tgt (identK k).cs n : ℤ) : ℚ) := by exact_mod_cast h
      rw [cast_tgt] at hq
      interval_cases k <;>
        simp only [identK, List.getD_cons_zero, List.getD_cons_succ] at hq <;> simp only [xk] <;> push_cast at hq <;>
        linear_combination hq / 48
    · rw [xkSet_eq_empty hn0 h8]
      unfold xk
      split <;> first | omega | simp
  · rw [hc]
    have h := card_xk_formula hn2 he (le_refl 2) (by norm_num)
    have hq : (48 : ℚ) * (xkSet n 2).card = ((tgt (identK 2).cs n : ℤ) : ℚ) := by exact_mod_cast h
    rw [cast_tgt] at hq
    simp only [identK, List.getD_cons_zero, List.getD_cons_succ] at hq
    rw [show Icc 3 7 = {3, 4, 5, 6, 7} by decide]
    simp only [sum_insert (by decide : 3 ∉ ({4, 5, 6, 7} : Finset ℕ)),
      sum_insert (by decide : 4 ∉ ({5, 6, 7} : Finset ℕ)), sum_insert (by decide : 5 ∉ ({6, 7} : Finset ℕ)),
      sum_insert (by decide : 6 ∉ ({7} : Finset ℕ)), sum_singleton]
    simp only [X, xk]
    push_cast at hq
    linear_combination hq / 48

end PolygonLines
