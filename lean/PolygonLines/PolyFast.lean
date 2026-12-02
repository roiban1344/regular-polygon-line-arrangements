import PolygonLines.FlatPoly

/-!
# A fast formula for the number of points of a polygon

On a piece the slice counts are differences of floors of linear functions of `x`, so their sum is
given by `sum_floor_lin` (`sum_slices_fast`). The kernel evaluates this in `O(c)` steps.
-/

namespace PolygonLines.FL

open Finset

/-- `Σ_{j < N} ⌊(a j + Λ) / c⌋` in closed form. -/
def fastF (a Λ : ℤ) (c N : ℕ) : ℤ :=
  a * c * ((N / c).choose 2 : ℕ) + (N / c : ℕ) * fsum a Λ c c + a * (N / c : ℕ) * (N % c : ℕ) +
    fsum a Λ c (N % c)

lemma fastF_eq (a Λ : ℤ) {c : ℕ} (hc : 0 < c) (N : ℕ) :
    ∑ j ∈ range N, (a * j + Λ) / c = fastF a Λ c N := by
  have := sum_floor_lin a Λ hc (N / c) (N % c)
  rw [Nat.div_add_mod] at this
  rw [this, fastF]

lemma Ioc_eq_image (A B : ℤ) :
    Finset.Ioc A B = (range (B - A).toNat).image (fun j : ℕ => A + 1 + j) := by
  ext x
  simp only [Finset.mem_Ioc, Finset.mem_image, Finset.mem_range]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨(x - A - 1).toNat, by omega, by omega⟩
  · rintro ⟨j, hj, rfl⟩
    omega

lemma sum_Ioc (A B : ℤ) (f : ℤ → ℤ) :
    ∑ x ∈ Finset.Ioc A B, f x = ∑ j ∈ range (B - A).toNat, f (A + 1 + j) := by
  rw [Ioc_eq_image, Finset.sum_image (by intro a _ b _ h; simpa using h)]

/-- The sum of the slice counts over `A < x ≤ B`. -/
def pieceFast (L U : Cons) (q A B : ℤ) : ℤ :=
  -(fastF (-U.e1) (-U.e1 * (A + 1) - q * U.γ) (-U.e2).toNat (B - A).toNat) -
    fastF (-L.e1) (-L.e1 * (A + 1) - q * L.γ) L.e2.toNat (B - A).toNat - ((B - A).toNat : ℤ)

/-- **The fast formula on a piece.** -/
theorem sum_slices_fast (L U : Cons) (hL : 0 < L.e2) (hU : U.e2 < 0) (q A B : ℤ) :
    ∑ x ∈ Finset.Ioc A B, sliceCount L U q x = pieceFast L U q A B := by
  rw [sum_Ioc]
  have hpt : ∀ j : ℕ, sliceCount L U q (A + 1 + j) =
      -(((-U.e1) * j + (-U.e1 * (A + 1) - q * U.γ)) / ((-U.e2).toNat : ℕ)) -
        (((-L.e1) * j + (-L.e1 * (A + 1) - q * L.γ)) / (L.e2.toNat : ℕ)) - 1 := by
    intro j
    unfold sliceCount
    rw [show ((-U.e2).toNat : ℤ) = -U.e2 by omega, show (L.e2.toNat : ℤ) = L.e2 by omega]
    congr 3 <;> ring
  rw [Finset.sum_congr rfl (fun j _ => hpt j), Finset.sum_sub_distrib, Finset.sum_sub_distrib,
    Finset.sum_neg_distrib, fastF_eq _ _ (by omega), fastF_eq _ _ (by omega)]
  simp [pieceFast]

end PolygonLines.FL
