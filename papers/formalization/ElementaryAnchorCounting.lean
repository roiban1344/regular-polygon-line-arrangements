import Mathlib.Tactic
import Mathlib.Data.Nat.Choose.Sum

/-!
# Counting an exterior pencil by its ordered anchors

Two secants are specified by their positions in the near-endpoint order.
The number of later secants is determined by the second position.
The formulas below apply to pencils of arbitrary multiplicity.
-/

namespace ElementaryAnchorCounting

open Finset BigOperators

/-- Pairs of secants in a k-fold pencil having precisely m later secants. -/
def anchors (k m : ℕ) : Finset (ℕ × ℕ) :=
  ((range k) ×ˢ (range k)).filter (fun p => p.1 < p.2 ∧ k - 1 - p.2 = m)

theorem anchor_card (k m : ℕ) : (anchors k m).card = k - (m+1) := by
  by_cases hm : m < k
  · have he : anchors k m = (range (k-1-m)) ×ˢ ({k-1-m} : Finset ℕ) := by
      ext ⟨i,j⟩
      simp only [anchors, mem_filter, mem_product, mem_range, mem_singleton]
      omega
    rw [he, card_product, card_range, card_singleton, mul_one]
    omega
  · have he : anchors k m = ∅ := by
      ext ⟨i,j⟩
      simp only [anchors,mem_filter,mem_product,mem_range,notMem_empty,iff_false]
      omega
    rw [he, card_empty]
    omega

/-- First sum of Pascal's identity, including the zero terms at the start. -/
theorem hockey (k r : ℕ) :
    ∑ m ∈ range k, m.choose r = k.choose (r+1) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [sum_range_succ, ih, Nat.choose_succ_succ]
    simp [Nat.succ_eq_add_one, Nat.add_comm]

/-- Counting subsets of r+2 secants by their first two positions. -/
theorem moment_from_anchors (k r : ℕ) :
    (∑ m ∈ range k, (k-(m+1))*m.choose r) = k.choose (r+2) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [sum_range_succ]
    simp only [Nat.sub_self, zero_mul, add_zero]
    have h : ∀ m ∈ range k, k+1-(m+1) = (k-(m+1))+1 := by
      intro m hm
      have := mem_range.mp hm
      omega
    rw [sum_congr rfl (fun m hm => by rw [h m hm, add_mul, one_mul]),
      sum_add_distrib, ih, hockey, Nat.choose_succ_succ]
    simp [Nat.succ_eq_add_one, Nat.add_comm, Nat.add_assoc, Nat.add_left_comm]

/-- A second difference isolates the multiplicity k = m+2. -/
theorem second_difference (k m : ℕ) :
    ((anchors k m).card : ℤ) - 2*((anchors k (m+1)).card : ℤ) +
      ((anchors k (m+2)).card : ℤ) = if k = m+2 then 1 else 0 := by
  simp only [anchor_card]
  split <;> omega

variable {ι : Type*}

/-- The histogram of physical anchors over a finite point set. -/
def histogram (points : Finset ι) (multiplicity : ι → ℕ) (m : ℕ) : ℕ :=
    ∑ p ∈ points, (anchors (multiplicity p) m).card

theorem histogram_second_difference (points : Finset ι) (multiplicity : ι → ℕ) (m : ℕ) :
    (histogram points multiplicity m : ℤ) - 2*(histogram points multiplicity (m+1) : ℤ) +
      (histogram points multiplicity (m+2) : ℤ) =
      ((points.filter (fun p => multiplicity p = m+2)).card : ℤ) := by
  simp only [histogram, Nat.cast_sum, mul_sum, ← sum_sub_distrib, ← sum_add_distrib,
    second_difference]
  exact sum_boole _ _

/-- Every point contributes k-1 anchors with zero later secants and k-2
anchors with exactly one later secant. -/
theorem histogram_point_count (points : Finset ι) (multiplicity : ι → ℕ)
    (hk : ∀ p ∈ points, 2 ≤ multiplicity p) :
    (histogram points multiplicity 0 : ℤ) - (histogram points multiplicity 1 : ℤ) =
      (points.card : ℤ) := by
  simp only [histogram,Nat.cast_sum,← sum_sub_distrib,anchor_card]
  calc
    _ = ∑ p ∈ points, (1 : ℤ) := by
      apply sum_congr rfl
      intro p hp
      have := hk p hp
      omega
    _ = (points.card : ℤ) := by simp

/-- After normalizing each anchor by rotation, the point count is n(H₀-H₁). -/
theorem exterior_from_histogram (points : Finset ι) (multiplicity : ι → ℕ)
    (hk : ∀ p ∈ points, 2 ≤ multiplicity p) (n H₀ H₁ : ℕ)
    (h₀ : histogram points multiplicity 0 = n*H₀)
    (h₁ : histogram points multiplicity 1 = n*H₁) :
    (points.card : ℤ) = (n : ℤ)*((H₀ : ℤ)-H₁) := by
  rw [← histogram_point_count points multiplicity hk,h₀,h₁]
  push_cast
  ring

#print axioms anchor_card
#print axioms moment_from_anchors
#print axioms histogram_second_difference
#print axioms exterior_from_histogram

end ElementaryAnchorCounting
