import Mathlib.Tactic
import Mathlib.Data.Rat.Floor

/-!
# Counting open intervals by their endpoints

At a boundary collision the reordered continuation reverses the phase
modulo integers. The periodic term therefore cancels with its partner.
The remaining constant is one half of the endpoint indicators.
-/

namespace ElementaryBoundaryCancellation

/-- Centered fractional part, taking value zero at integers. -/
def saw (x : ℚ) : ℚ := x - ((⌊x⌋ : ℚ) + (⌈x⌉ : ℚ)) / 2

/-- Indicator of membership in the integer lattice. -/
def integerHit (x : ℚ) : ℚ := 1 + (⌊x⌋ : ℚ) - (⌈x⌉ : ℚ)

theorem integerHit_integral (x : ℚ) (h : x ∈ Set.range (Int.cast : ℤ → ℚ)) :
    integerHit x = 1 := by
  obtain ⟨z,rfl⟩ := h
  simp [integerHit]

theorem integerHit_nonintegral (x : ℚ) (h : x ∉ Set.range (Int.cast : ℤ → ℚ)) :
    integerHit x = 0 := by
  have hc := (Int.ceil_eq_floor_add_one_iff_notMem x).2 h
  simp only [integerHit, hc, Int.cast_add, Int.cast_one]
  ring

theorem saw_neg (x : ℚ) : saw (-x) = -saw x := by
  simp only [saw, Int.floor_neg, Int.ceil_neg, Int.cast_neg]
  ring

theorem saw_add_int (x : ℚ) (z : ℤ) : saw (x + z) = saw x := by
  simp only [saw, Int.floor_add_intCast, Int.ceil_add_intCast, Int.cast_add]
  ring

/-- Exact decomposition of the number of lattice points in an open interval.
The two centered fractional parts are the inward-oriented endpoint terms. -/
theorem open_interval_decomposition (a b : ℚ) :
    (⌈b⌉ : ℚ) - (⌊a⌋ : ℚ) - 1 =
      b - a - (integerHit a + integerHit b) / 2 + saw a + saw (-b) := by
  rw [saw_neg]
  unfold integerHit saw
  ring

/-- Valid after any allowed dilation: two opposite phases modulo integers
have cancelling centered fractional parts. -/
theorem opposite_phase (k z : ℤ) (a b : ℚ) (hab : a + b = z) :
    saw ((k : ℚ) * a) + saw ((k : ℚ) * b) = 0 := by
  have hb : (k : ℚ) * b = -((k : ℚ) * a) + ((k * z : ℤ) : ℚ) := by
    push_cast
    rw [← hab]
    ring
  rw [hb, saw_add_int, saw_neg]
  ring

/-- Phases zero and one half modulo integers are individually harmless. -/
theorem self_opposite_phase (k z : ℤ) (a : ℚ) (ha : a + a = z) :
    saw ((k : ℚ) * a) = 0 := by
  have h := opposite_phase k z a a ha
  linarith

/-- An affine arc parameter with denominator D is only sampled at n=D*k.
The opposite-phase condition is imposed at the primitive scale D. -/
theorem allowed_dilation_cancellation (D n k z : ℤ) (a b : ℚ)
    (hn : n = D * k) (hab : (D : ℚ) * a + (D : ℚ) * b = z) :
    saw ((n : ℚ) * a) + saw ((n : ℚ) * b) = 0 := by
  have h := opposite_phase k z ((D : ℚ) * a) ((D : ℚ) * b) hab
  subst n
  push_cast
  rw [show (D : ℚ) * (k : ℚ) * a = (k : ℚ) * ((D : ℚ) * a) by ring,
      show (D : ℚ) * (k : ℚ) * b = (k : ℚ) * ((D : ℚ) * b) by ring]
  exact h

/-- Cancellation for any finite collection of pairs, preserving signed
inclusion-exclusion weights. No global period or residue classes occur. -/
theorem weighted_pairs_cancel (k : ℤ) (pairs : List (ℚ × ℚ × ℤ))
    (h : ∀ p ∈ pairs, ∃ z : ℤ, p.1 + p.2.1 = z) :
    (pairs.map (fun p => (p.2.2 : ℚ) *
      (saw ((k : ℚ) * p.1) + saw ((k : ℚ) * p.2.1)))).sum = 0 := by
  induction pairs with
  | nil => simp
  | cons p ps ih =>
    obtain ⟨z,hz⟩ := h p (by simp)
    have ht := ih (fun q hq => h q (List.mem_cons_of_mem p hq))
    simp only [List.map_cons, List.sum_cons, opposite_phase k z _ _ hz, mul_zero, ht, add_zero]

#print axioms integerHit_integral
#print axioms integerHit_nonintegral
#print axioms open_interval_decomposition
#print axioms opposite_phase
#print axioms self_opposite_phase
#print axioms allowed_dilation_cancellation
#print axioms weighted_pairs_cancel

end ElementaryBoundaryCancellation
