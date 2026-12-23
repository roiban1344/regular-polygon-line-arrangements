import TripleChordRigidity
import Mathlib.RingTheory.Localization.Integral
import Mathlib.RingTheory.RootsOfUnity.Complex

/-!
# Rational direction substitution (Paper XV)

Clearing the finitely many rational denominators extends the integer
cyclic-convolution proof to rational relations. Every primitive root of
the same order is a coprime power. No cyclotomic-polynomial irreducibility
or minimal-polynomial theorem is needed.
-/

namespace ElementarySubstitution

open Polynomial

variable {F : Type*} [Field F] [CharZero F]

theorem rational_eval_substitution {n m : ℕ} {z : F}
    (hn : 0 < n) (hz : IsPrimitiveRoot z n) (hm : m.Coprime n)
    (f : ℚ[X]) (h : aeval z f = 0) : aeval (z ^ m) f = 0 := by
  let q := IsLocalization.integerNormalization (nonZeroDivisors ℤ) f
  have hq : aeval z q = 0 :=
    IsLocalization.integerNormalization_aeval_eq_zero _ f h
  have hp := TripleChordRigidity.rotation_substitution hn hz hm q hq
  obtain ⟨b, hb, he⟩ := IsLocalization.integerNormalization_spec
    (nonZeroDivisors ℤ) f
  change q.map (algebraMap ℤ ℚ) = b • f at he
  have hmap := Polynomial.aeval_map_algebraMap ℚ (z^m) q
  rw [he, hp] at hmap
  have hb0 : (b : F) ≠ 0 := by exact_mod_cast (nonZeroDivisors.ne_zero hb)
  have hmul : (b : F) * aeval (z^m) f = 0 := by
    simpa using hmap
  exact (mul_eq_zero.mp hmul).resolve_left hb0

/-- Rational polynomial relations are invariant under changing the primitive
root, via direction substitution and denominator clearing. -/
theorem rational_eval_zero_iff {n : ℕ} {z w : F}
    (hn : 0 < n) (hz : IsPrimitiveRoot z n) (hw : IsPrimitiveRoot w n)
    (f : ℚ[X]) : aeval z f = 0 ↔ aeval w f = 0 := by
  have : NeZero n := ⟨hn.ne'⟩
  have forward (a b : F) (ha : IsPrimitiveRoot a n) (hb : IsPrimitiveRoot b n)
      (h : aeval a f = 0) : aeval b f = 0 := by
    obtain ⟨m, _, hm, rfl⟩ := (ha.isPrimitiveRoot_iff).mp hb
    exact rational_eval_substitution hn ha hm f h
  exact ⟨forward z w hz hw, forward w z hw hz⟩

#print axioms rational_eval_substitution
#print axioms rational_eval_zero_iff

end ElementarySubstitution
