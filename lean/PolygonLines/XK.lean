import PolygonLines.Exterior24

/-!
# The numbers of exterior points on exactly `k` lines

`x_k(n)`: the intersection points outside the circle on exactly `k` lines. By binomial inversion of
`b_j = Σ_k C(k, j) x_k` (`card_xk_eq`), and `2 b_j = n L_j`, the closed formulas give
`48 x_k(n) = tgt (identK k).cs n` for even `n ≥ 2` and `k = 2, …, 7` (`card_xk_formula`).
-/

namespace PolygonLines.FL

open PolygonLines S3 Finset

/-- The intersection points outside the circle on exactly `k` lines. -/
noncomputable def xkSet (n k : ℕ) : Finset ℂ := by
  classical exact (Efin n).filter (fun z => (through n z).card = k)

/-- The coefficient of the inversion. -/
def invC (k j : ℕ) : ℤ := if k ≤ j then (-1 : ℤ) ^ (j - k) * (j.choose k : ℤ) else 0

lemma inv_choose (m k M : ℕ) (hm : m ≤ M) :
    ∑ j ∈ range (M + 1), invC k j * (m.choose j : ℤ) = if m = k then 1 else 0 := by
  by_cases hkm : k ≤ m
  · have e : ∀ j ∈ range (M + 1), invC k j * (m.choose j : ℤ) =
        if k ≤ j ∧ j ≤ m then (m.choose k : ℤ) * ((-1 : ℤ) ^ (j - k) * ((m - k).choose (j - k) : ℤ)) else 0 := by
      intro j _
      unfold invC
      by_cases h1 : k ≤ j
      · by_cases h2 : j ≤ m
        · rw [if_pos h1, if_pos ⟨h1, h2⟩]
          have := Nat.choose_mul (n := m) (k := j) (s := k) h1
          have e' : ((m.choose j : ℤ) * (j.choose k : ℤ)) = (m.choose k : ℤ) * ((m - k).choose (j - k) : ℤ) := by
            exact_mod_cast this
          linear_combination (-1 : ℤ) ^ (j - k) * e'
        · rw [if_pos h1, if_neg (fun h => h2 h.2), Nat.choose_eq_zero_of_lt (by omega : m < j)]; simp
      · rw [if_neg h1, if_neg (fun h => h1 h.1)]; simp
    rw [Finset.sum_congr rfl e, ← Finset.sum_filter]
    have hs : (range (M + 1)).filter (fun j => k ≤ j ∧ j ≤ m) = (range (m - k + 1)).map ⟨(· + k), add_left_injective k⟩ := by
      ext j
      simp only [mem_filter, mem_range, mem_map, Function.Embedding.coeFn_mk]
      constructor
      · rintro ⟨-, h1, h2⟩; exact ⟨j - k, by omega, by omega⟩
      · rintro ⟨i, hi, rfl⟩; omega
    rw [hs, Finset.sum_map]
    simp only [Function.Embedding.coeFn_mk, Nat.add_sub_cancel]
    rw [← Finset.mul_sum, Int.alternating_sum_range_choose]
    by_cases h : m = k
    · subst h; simp
    · rw [if_neg (by omega), if_neg h]; simp
  · rw [if_neg (show m ≠ k by omega)]
    apply Finset.sum_eq_zero
    intro j _
    unfold invC
    split_ifs with h
    · rw [Nat.choose_eq_zero_of_lt (show m < j by omega)]; simp
    · simp

/-- **Binomial inversion.** For `k ≥ 2`, `x_k = Σ_j (-1)^{j-k} C(j, k) b_j`. -/
theorem card_xk_eq {n k : ℕ} (hk : 2 ≤ k) :
    ((xkSet n k).card : ℤ) = ∑ j ∈ Ico 2 ((pairs n).card + 1), invC k j * (bset n j).card := by
  classical
  have hm : ∀ z ∈ Efin n, (through n z).card ≤ (pairs n).card := fun z _ => card_le_card (filter_subset _ _)
  have e1 : ∀ j ∈ Ico 2 ((pairs n).card + 1), invC k j * ((bset n j).card : ℤ) =
      ∑ z ∈ Efin n, invC k j * ((through n z).card.choose j : ℤ) := by
    intro j hj
    rw [card_bset (Finset.mem_Ico.mp hj).1, Nat.cast_sum, Finset.mul_sum]
  rw [Finset.sum_congr rfl e1, Finset.sum_comm]
  have e2 : ∀ z ∈ Efin n, ∑ j ∈ Ico 2 ((pairs n).card + 1), invC k j * ((through n z).card.choose j : ℤ) =
      if (through n z).card = k then 1 else 0 := by
    intro z hz
    rw [← inv_choose _ k _ (hm z hz)]
    apply Finset.sum_subset (fun j hj => by simp only [Finset.mem_Ico, Finset.mem_range] at hj ⊢; omega)
    intro j hj hj'
    simp only [Finset.mem_Ico, Finset.mem_range, not_and, not_lt] at hj hj'
    unfold invC; rw [if_neg (by omega)]; simp
  rw [Finset.sum_congr rfl e2, Finset.sum_boole]
  simp [xkSet]

/-- **The `k`-fold exterior points.** For every even `n ≥ 2` and `2 ≤ k ≤ 7`, `48 x_k(n)` is the formula
of Paper I. -/
theorem card_xk_formula {n k : ℕ} (hn : 2 ≤ n) (he : Even n) (hk2 : 2 ≤ k) (hk7 : k ≤ 7) :
    48 * ((xkSet n k).card : ℤ) = tgt (identK k).cs n := by
  have hn0 : 0 < n := by omega
  have hL : ∀ j, 2 ≤ j → 2 * ((bset n j).card : ℤ) = n * (Lset n j).card := by
    intro j hj; exact_mod_cast two_mul_b hn0 hj
  have h2 : 2 * ((xkSet n k).card : ℤ) =
      ∑ j ∈ Ico 2 ((pairs n).card + 1), invC k j * (n * (Lset n j).card) := by
    rw [card_xk_eq hk2, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j hj
    rw [← hL j (Finset.mem_Ico.mp hj).1]; ring
  have hzero8 : ∀ j : ℕ, 8 ≤ j → invC k j * (n * (Lset n j).card) = 0 := by
    intro j hj; rw [card_Lset_ge8 hn0 hj]; simp
  have hzeroP : ∀ j : ℕ, (pairs n).card < j → invC k j * (n * (Lset n j).card) = 0 := by
    intro j hj
    by_cases hj2 : 2 ≤ j
    · have hb : (bset n j).card = 0 := by
        rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
        intro T hT
        have := bset_sub hT
        have := Finset.card_le_card this.1
        omega
      rw [← hL j hj2, hb]; simp
    · unfold invC; rw [if_neg (by omega)]; simp
  rw [sum_range_eq hzero8 hzeroP] at h2
  rw [show Ico 2 8 = {2, 3, 4, 5, 6, 7} by decide] at h2
  simp only [Finset.sum_insert (by decide : 2 ∉ ({3, 4, 5, 6, 7} : Finset ℕ)),
    Finset.sum_insert (by decide : 3 ∉ ({4, 5, 6, 7} : Finset ℕ)),
    Finset.sum_insert (by decide : 4 ∉ ({5, 6, 7} : Finset ℕ)),
    Finset.sum_insert (by decide : 5 ∉ ({6, 7} : Finset ℕ)),
    Finset.sum_insert (by decide : 6 ∉ ({7} : Finset ℕ)), Finset.sum_singleton] at h2
  have hid := ident_all hn he (I := identK k) (by interval_cases k <;> simp [idents])
  rw [Lvals_eq hn0, comb_six] at hid
  interval_cases k <;>
    simp only [identK, invC, List.getD_cons_zero, List.getD_cons_succ] at hid h2 ⊢ <;> norm_num at hid h2 <;>
    (try simp only [show Nat.choose 2 2 = 1 by decide, show Nat.choose 3 2 = 3 by decide, show Nat.choose 3 3 = 1 by decide, show Nat.choose 4 2 = 6 by decide, show Nat.choose 4 3 = 4 by decide, show Nat.choose 4 4 = 1 by decide, show Nat.choose 5 2 = 10 by decide, show Nat.choose 5 3 = 10 by decide, show Nat.choose 5 4 = 5 by decide, show Nat.choose 5 5 = 1 by decide, show Nat.choose 6 2 = 15 by decide, show Nat.choose 6 3 = 20 by decide, show Nat.choose 6 4 = 15 by decide, show Nat.choose 6 5 = 6 by decide, show Nat.choose 6 6 = 1 by decide, show Nat.choose 7 2 = 21 by decide, show Nat.choose 7 3 = 35 by decide, show Nat.choose 7 4 = 35 by decide, show Nat.choose 7 5 = 21 by decide, show Nat.choose 7 6 = 7 by decide, show Nat.choose 7 7 = 1 by decide] at h2) <;>
    linear_combination 24 * h2 + hid

end PolygonLines.FL
