import PolygonLines.ExtPoly
import PolygonLines.InclExcl
import PolygonLines.ClassChecks

/-!
# The number of exterior intersection points

**Theorem** (`card_extPoints_formula`). For every even `n ≥ 2`,
`24 X(n) = tgt identX.cs n`, where `X(n)` is the number of intersection points outside the circle.
-/

namespace PolygonLines.FL

open PolygonLines S3 Finset

/-- **The identities for every even `n ≥ 2`.** -/
theorem ident_all {n : ℕ} (hn : 2 ≤ n) (he : Even n) {I : Ident} (hI : I ∈ idents) :
    I.scale * (n : ℤ) * comb I.as (Lvals n) = tgt I.cs n := by
  set ρ := (n - 1) % 2520 + 1 with hρ
  set t := (n - 1) / 2520 with ht
  have hnt : n = 2520 * t + ρ := by
    have := Nat.div_add_mod (n - 1) 2520; omega
  have hρ1 : 1 ≤ ρ := by omega
  have hρ2 : ρ ≤ 2520 := by have := Nat.mod_lt (n - 1) (show 0 < 2520 by norm_num); omega
  have hρe : ρ % 2 = 0 := by
    obtain ⟨k, hk⟩ := he
    omega
  have hc : classOK ρ = true := by
    have h := class_all (ρ / 2) (by omega) (by omega)
    rwa [show 2 * (ρ / 2) = ρ by omega] at h
  have := ident_of_class hρ1 hc hI t
  rw [← hnt] at this
  exact this

/-- The closed formulas are the counts. -/
theorem Lvals_eq {n : ℕ} (hn : 0 < n) :
    Lvals n = [((Lset n 2).card : ℤ), (Lset n 3).card, (Lset n 4).card, (Lset n 5).card, (Lset n 6).card,
      (Lset n 7).card] := by
  rw [card_Lset2_cnt hn, card_Lset3_eq hn, card_Lset4 hn, card_Lset5 hn, card_Lset6 hn, card_Lset7 hn]
  rfl

lemma comb_six (as : List ℤ) (a b c d e f : ℤ) :
    comb as [a, b, c, d, e, f] = as.getD 0 0 * a + as.getD 1 0 * b + as.getD 2 0 * c + as.getD 3 0 * d +
      as.getD 4 0 * e + as.getD 5 0 * f := by
  simp [comb, List.range_succ]; ring

lemma sum_range_eq {f : ℕ → ℤ} {P : ℕ} (h1 : ∀ j, 8 ≤ j → f j = 0) (h2 : ∀ j, P < j → f j = 0) :
    ∑ j ∈ Ico 2 (P + 1), f j = ∑ j ∈ Ico 2 8, f j := by
  have hM : ∀ M, P + 1 ≤ M → 8 ≤ M → ∑ j ∈ Ico 2 M, f j = ∑ j ∈ Ico 2 (P + 1), f j ∧
      ∑ j ∈ Ico 2 M, f j = ∑ j ∈ Ico 2 8, f j := by
    intro M hP h8
    constructor
    · symm; apply Finset.sum_subset (Finset.Ico_subset_Ico_right hP)
      intro j hj hj'; simp only [Finset.mem_Ico] at hj hj'; exact h2 j (by omega)
    · symm; apply Finset.sum_subset (Finset.Ico_subset_Ico_right h8)
      intro j hj hj'; simp only [Finset.mem_Ico] at hj hj'; exact h1 j (by omega)
  obtain ⟨a, b⟩ := hM (max (P + 1) 8) (le_max_left _ _) (le_max_right _ _)
  rw [← a, b]

/-- **The number of exterior intersection points.** For every even `n ≥ 2`, `24 X(n)` is the formula of Paper I. -/
theorem card_extPoints_formula {n : ℕ} (hn : 2 ≤ n) (he : Even n) :
    24 * ((extPoints n).ncard : ℤ) = tgt identX.cs n := by
  have hn0 : 0 < n := by omega
  have hL : ∀ j, 2 ≤ j → 2 * ((bset n j).card : ℤ) = n * (Lset n j).card := by
    intro j hj; exact_mod_cast two_mul_b hn0 hj
  have h2X : 2 * ((extPoints n).ncard : ℤ) =
      ∑ j ∈ Ico 2 ((pairs n).card + 1), (-1 : ℤ) ^ j * ((j : ℤ) - 1) * (n * (Lset n j).card) := by
    rw [card_extPoints, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j hj
    rw [← hL j (Finset.mem_Ico.mp hj).1]; ring
  have hzero8 : ∀ j : ℕ, 8 ≤ j → (-1 : ℤ) ^ j * ((j : ℤ) - 1) * (n * (Lset n j).card) = 0 := by
    intro j hj; rw [card_Lset_ge8 hn0 hj]; simp
  have hzeroP : ∀ j : ℕ, (pairs n).card < j → (-1 : ℤ) ^ j * ((j : ℤ) - 1) * (n * (Lset n j).card) = 0 := by
    intro j hj
    by_cases hj2 : 2 ≤ j
    · have hb : (bset n j).card = 0 := by
        rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
        intro T hT
        have := bset_sub hT
        have := Finset.card_le_card this.1
        omega
      rw [← hL j hj2, hb]; simp
    · have : j = 1 := by omega
      subst this; simp
  rw [sum_range_eq hzero8 hzeroP] at h2X
  rw [show Ico 2 8 = {2, 3, 4, 5, 6, 7} by decide] at h2X
  simp only [Finset.sum_insert (by decide : 2 ∉ ({3, 4, 5, 6, 7} : Finset ℕ)),
    Finset.sum_insert (by decide : 3 ∉ ({4, 5, 6, 7} : Finset ℕ)),
    Finset.sum_insert (by decide : 4 ∉ ({5, 6, 7} : Finset ℕ)),
    Finset.sum_insert (by decide : 5 ∉ ({6, 7} : Finset ℕ)),
    Finset.sum_insert (by decide : 6 ∉ ({7} : Finset ℕ)), Finset.sum_singleton] at h2X
  have hid := ident_all hn he (I := identX) (by simp [idents])
  rw [Lvals_eq hn0, comb_six] at hid
  simp only [identX, List.getD_cons_zero, List.getD_cons_succ] at hid ⊢
  linear_combination 12 * h2X + hid

end PolygonLines.FL
