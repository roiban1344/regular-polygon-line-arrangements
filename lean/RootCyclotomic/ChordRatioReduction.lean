import RootCyclotomic.ChordRatioCertificate
import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots

/-!
# Reduction of cyclotomic identities modulo the certificate prime

An integer polynomial identity at a primitive 420th root in a characteristic
zero field persists at the certificate root. Combined with the finite-field
separation theorem, this excludes collisions of two moving squared lengths
on the 420-grid in characteristic zero.
-/

namespace PaperXI.ChordRatio

open Polynomial

private theorem positive_conductor : 0 < conductor := by decide

/-- An identity in the ring of cyclotomic integers remains true after reduction. -/
theorem reduce_polynomial {K : Type*} [Field K] [CharZero K]
    {z : K} (hz : IsPrimitiveRoot z conductor) (f : ℤ[X])
    (hf : aeval z f = 0) : aeval root f = 0 := by
  haveI : Fact (Nat.Prime prime) := ⟨prime_isPrime⟩
  have hdiv := minpoly.isIntegrallyClosed_dvd (hz.isIntegral positive_conductor) hf
  rw [← cyclotomic_eq_minpoly hz positive_conductor] at hdiv
  obtain ⟨g, hg⟩ := hdiv
  have hprimitive : IsPrimitiveRoot root conductor := by
    rw [← root_order]
    exact IsPrimitiveRoot.orderOf root
  have hroot : aeval root (cyclotomic conductor ℤ) = 0 := by
    simpa [aeval_def, eval₂_eq_eval_map, IsRoot.def, map_cyclotomic]
      using hprimitive.isRoot_cyclotomic positive_conductor
  rw [hg, map_mul, hroot, zero_mul]

/-- Polynomial expression using nonnegative powers for both roots. -/
noncomputable def chordPolynomial (k : ℕ) : ℤ[X] :=
  2 - X ^ (k % conductor) - X ^ ((conductor - k % conductor) % conductor)

theorem eval_chordPolynomial (k : ℕ) : aeval root (chordPolynomial k) = chordSquare k := by
  simp [chordPolynomial, chordSquare, map_ofNat]

/-- Equality of cross products over a characteristic-zero field at a primitive
root implies equality of the two finite-field scaling factors. -/
theorem grid_collision {K : Type*} [Field K] [CharZero K]
    {z : K} (hz : IsPrimitiveRoot z conductor) {u k l : ℕ}
    (hu : u ∈ representatives) (hk : k ∈ movingIndices u) (hl : l ∈ movingIndices u)
    (he : aeval z (chordPolynomial (u * k)) * aeval z (chordPolynomial l) =
          aeval z (chordPolynomial (u * l)) * aeval z (chordPolynomial k)) : k = l := by
  haveI : Fact (Nat.Prime prime) := ⟨prime_isPrime⟩
  have hp : aeval z (chordPolynomial (u * k) * chordPolynomial l -
      chordPolynomial (u * l) * chordPolynomial k) = 0 := by
    simp only [map_sub, map_mul, he, sub_self]
  have hmod := reduce_polynomial hz _ hp
  simp only [map_sub, map_mul, eval_chordPolynomial, sub_eq_zero] at hmod
  have mem_range' {j : ℕ} (hj : j ∈ movingIndices u) :
      j ∈ (List.range 209).map Nat.succ ++ [210] := by
    unfold movingIndices at hj
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp (List.mem_filter.mp hj).1
    simp only [List.mem_append, List.mem_map, List.mem_range, List.mem_singleton] at *
    by_cases h : a < 209
    · exact Or.inl ⟨a, h, rfl⟩
    · right; omega
  have hkn := chord_nonzero k (mem_range' hk)
  have hln := chord_nonzero l (mem_range' hl)
  apply scaling_injective hu hk hl
  unfold scaling
  rw [← div_eq_mul_inv, ← div_eq_mul_inv]
  exact (div_eq_div_iff hkn hln).mpr hmod

#print axioms reduce_polynomial
#print axioms grid_collision

end PaperXI.ChordRatio
