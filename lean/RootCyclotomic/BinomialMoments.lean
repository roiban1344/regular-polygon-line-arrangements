import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic

/-!
# Recovering multiplicities from concurrent-subset counts

The final inversion in Paper XI, Theorem 1 (notes 32).
This file proves the identity for arbitrary integer-valued multiplicity counts.
-/

namespace PaperXI.Moments
open Finset

def coefficient (k j : ℕ) : ℤ := (-1) ^ (j - k) * (j.choose k : ℤ)

theorem kernel (m k : ℕ) :
    (∑ j ∈ range (m + 1), coefficient k j * (m.choose j : ℤ)) =
      if m = k then 1 else 0 := by
  by_cases hk : k ≤ m
  · have hsum : ∑ j ∈ range k, coefficient k j * (m.choose j : ℤ) = 0 := by
      apply sum_eq_zero
      intro j hj
      simp [coefficient, Nat.choose_eq_zero_of_lt (mem_range.mp hj)]
    calc
      _ = (∑ j ∈ range (k + (m - k + 1)), coefficient k j * (m.choose j : ℤ)) := by
        rw [show k + (m - k + 1) = m + 1 by omega]
      _ = ∑ j ∈ range (m - k + 1),
          coefficient k (k + j) * (m.choose (k + j) : ℤ) := by
        rw [sum_range_add, hsum, zero_add]
      _ = (m.choose k : ℤ) *
          ∑ j ∈ range (m - k + 1), ((-1 : ℤ) ^ j * ((m - k).choose j : ℤ)) := by
        rw [mul_sum]
        apply sum_congr rfl
        intro j _
        have hc : (m.choose (k + j) : ℤ) * ((k + j).choose k : ℤ) =
            (m.choose k : ℤ) * ((m - k).choose j : ℤ) := by
          exact_mod_cast (show m.choose (k + j) * (k + j).choose k =
              m.choose k * (m-k).choose j by
            rw [Nat.choose_mul (by omega : k ≤ k + j)]
            simp)
        unfold coefficient
        rw [show k+j-k=j by omega]
        linear_combination (-1 : ℤ)^j * hc
      _ = _ := by
        rw [Int.alternating_sum_range_choose]
        by_cases he : m = k
        · subst k
          simp
        · have hp : m - k ≠ 0 := by omega
          simp [hp, he]
  · have he : m ≠ k := by omega
    rw [if_neg he]
    apply sum_eq_zero
    intro j hj
    have hjk : j < k := by have := mem_range.mp hj; omega
    simp [coefficient, Nat.choose_eq_zero_of_lt hjk]

theorem kernel_bounded {N m k : ℕ} (hm : m ≤ N) :
    (∑ j ∈ range (N + 1), coefficient k j * (m.choose j : ℤ)) =
      if m = k then 1 else 0 := by
  rw [← kernel m k]
  symm
  apply sum_subset
  · exact range_mono (by omega)
  · intro j hj hnot
    have hjm : m < j := by simpa [mem_range, not_lt] using hnot
    simp [Nat.choose_eq_zero_of_lt hjm]

def moment (N : ℕ) (counts : ℕ → ℤ) (j : ℕ) : ℤ :=
  ∑ m ∈ range (N + 1), (m.choose j : ℤ) * counts m

theorem invert_moments {N k : ℕ} (hk : k ≤ N) (counts : ℕ → ℤ) :
    (∑ j ∈ range (N + 1), coefficient k j * moment N counts j) = counts k := by
  unfold moment
  simp_rw [mul_sum]
  rw [sum_comm]
  calc
    _ = ∑ m ∈ range (N + 1),
          (∑ j ∈ range (N + 1), coefficient k j * (m.choose j : ℤ)) * counts m := by
      apply sum_congr rfl
      intro m _
      rw [sum_mul]
      apply sum_congr rfl
      intro j _
      ring
    _ = ∑ m ∈ range (N + 1), (if m = k then 1 else 0) * counts m := by
      apply sum_congr rfl
      intro m hm
      rw [kernel_bounded (Nat.le_of_lt_succ (mem_range.mp hm))]
    _ = counts k := by
      simp [ite_mul, mem_range, Nat.lt_succ_of_le hk]

#print axioms kernel
#print axioms invert_moments

end PaperXI.Moments
