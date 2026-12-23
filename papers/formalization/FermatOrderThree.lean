import Mathlib.Tactic

/-!
# Opposite pairs for a semiregular subgroup of order three

The final algebraic implication in the Picard-rank preservation criterion of Paper XIII. The Fourier classification
of pure tuples is a separate theorem; here it supplies `hx` and `hy`.
The ring may be composite-modulus ZMod, including zero divisors.
-/

namespace FermatOrderThree

variable {R : Type*} [CommRing R]

theorem opposite_pairs (p a b x y : R)
    (h : p ^ 2 + p + 1 = 0) (hu : IsUnit (1 - p))
    (ha : a ≠ 0) (hb : b ≠ 0)
    (hx : x = 1 ∨ x = p ∨ x = p ^ 2)
    (hy : y = 1 ∨ y = p ∨ y = p ^ 2)
    (hs : a - x * a + b - y * b = 0) :
    (a = x * a ∧ b = y * b) ∨
    (a = -b ∧ x * a = -(y * b)) ∨
    (a = y * b ∧ b = x * a) := by
  have hp3 : p ^ 3 = 1 := by linear_combination (p - 1) * h
  have cancel (z : R) (hz : (1 - p) * z = 0) : z = 0 :=
    hu.mul_left_cancel (hz.trans (mul_zero _).symm)
  have cancel2 (z : R) (hz : (1 - p ^ 2) * z = 0) : z = 0 := by
    apply cancel
    linear_combination -p * hz - z * hp3
  rcases hx with hx | hx | hx <;> rcases hy with hy | hy | hy <;> subst x <;> subst y
  · simp
  · exfalso
    apply hb (cancel b _)
    linear_combination hs
  · exfalso
    apply hb (cancel2 b _)
    linear_combination hs
  · exfalso
    apply ha (cancel a _)
    linear_combination hs
  · have hab : a + b = 0 := cancel (a + b) (by linear_combination hs)
    right; left
    constructor
    · linear_combination hab
    · linear_combination p * hab
  · have hab : b - p * a = 0 := cancel (b - p * a) (by
      linear_combination -p * hs - b * hp3)
    right; right
    constructor
    · linear_combination -p ^ 2 * hab - a * hp3
    · linear_combination hab
  · exfalso
    apply ha (cancel2 a _)
    linear_combination hs
  · have hab : a - p * b = 0 := cancel (a - p * b) (by
      linear_combination -p * hs - a * hp3)
    right; right
    constructor
    · linear_combination hab
    · linear_combination -p ^ 2 * hab - b * hp3
  · have hab : a + b = 0 := cancel2 (a + b) (by linear_combination hs)
    right; left
    constructor
    · linear_combination hab
    · linear_combination p ^ 2 * hab

#print axioms opposite_pairs

end FermatOrderThree
