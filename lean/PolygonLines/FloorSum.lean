import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic

/-!
# Sums of floors of linear functions

`Σ_{j < c M + r} ⌊(a j + Λ) / c⌋ = a c C(M, 2) + M F(c) + a M r + F(r)` with
`F(m) = Σ_{i < m} ⌊(a i + Λ) / c⌋` (`sum_floor_lin`): the summand increases by `a` when `j` increases
by `c`. (Division of integers by `c > 0` is the floor.)
-/

namespace PolygonLines.FL

open Finset

/-- `F(m) = Σ_{i < m} ⌊(a i + Λ) / c⌋`. -/
def fsum (a Λ : ℤ) (c m : ℕ) : ℤ := ∑ i ∈ range m, (a * i + Λ) / c

lemma floor_shift (a Λ : ℤ) {c : ℕ} (hc : 0 < c) (l i : ℕ) :
    (a * ((c * l + i : ℕ) : ℤ) + Λ) / c = a * l + (a * i + Λ) / c := by
  have hc' : ((c : ℕ) : ℤ) ≠ 0 := by exact_mod_cast hc.ne'
  push_cast
  rw [show a * ((c : ℤ) * l + i) + Λ = (a * i + Λ) + (c : ℤ) * (a * l) by ring,
    Int.add_mul_ediv_left _ _ hc']
  ring

lemma sum_blocks (a Λ : ℤ) {c : ℕ} (hc : 0 < c) (M : ℕ) :
    ∑ j ∈ range (c * M), (a * j + Λ) / c = a * c * (M.choose 2 : ℕ) + M * fsum a Λ c c := by
  induction M with
  | zero => simp
  | succ M ih =>
    rw [show c * (M + 1) = c * M + c by ring, Finset.sum_range_add, ih]
    have : ∑ i ∈ range c, (a * ((c * M + i : ℕ) : ℤ) + Λ) / c = c * (a * M) + fsum a Λ c c := by
      unfold fsum
      rw [Finset.sum_congr rfl (fun i _ => floor_shift a Λ hc M i), Finset.sum_add_distrib]
      simp [Finset.sum_const, Finset.card_range]
    simp only [Nat.cast_add] at this ⊢
    rw [this, Nat.choose_succ_succ, Nat.choose_one_right]
    push_cast; ring

/-- **The sum of floors of a linear function.** -/
theorem sum_floor_lin (a Λ : ℤ) {c : ℕ} (hc : 0 < c) (M r : ℕ) :
    ∑ j ∈ range (c * M + r), (a * j + Λ) / c =
      a * c * (M.choose 2 : ℕ) + M * fsum a Λ c c + a * M * r + fsum a Λ c r := by
  rw [Finset.sum_range_add, sum_blocks a Λ hc M]
  have : ∑ i ∈ range r, (a * ((c * M + i : ℕ) : ℤ) + Λ) / c = a * M * r + fsum a Λ c r := by
    unfold fsum
    rw [Finset.sum_congr rfl (fun i _ => floor_shift a Λ hc M i), Finset.sum_add_distrib]
    simp [Finset.sum_const, Finset.card_range]; ring
  simp only [Nat.cast_add] at this ⊢
  rw [this]; ring

end PolygonLines.FL
