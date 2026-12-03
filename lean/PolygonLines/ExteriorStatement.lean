import PolygonLines.InclExcl

/-!
# The counts outside the circle, as stated in Paper I

Parts (2) and (3) of the main theorem of Paper I, with the formulas written as in the paper:
the number `X n` of intersection points outside the circle, and the number `xk k n` of those that
lie on exactly `k` lines (`k ≥ 3`; `x₂ = X - Σ_{k ≥ 3} x_k`). The proof is `exteriorStatement` in the
target `Full`.
-/

namespace PolygonLines

/-- The chords whose lines pass through `z`. -/
def chordsThrough (n : ℕ) (z : ℂ) : Set (Chord n) := {c | z ∈ c.line}

/-- The intersection points outside the circle that lie on exactly `k` lines. -/
def extPointsOn (n k : ℕ) : Set ℂ := {z | z ∈ extPoints n ∧ (chordsThrough n z).ncard = k}

/-- The number of intersection points outside the circle for even `n ≥ 4` (Paper I, Theorem 1.1 (2)). -/
def X (n : ℕ) : ℚ :=
  n * (n ^ 3 / 12 - n ^ 2 + 65 * n / 12 - 15 / 2 - 7 / 2 * δ 4 n + (71 - 25 * n / 2) * δ 6 n
    + 74 * δ 12 n + 108 * δ 18 n + 68 * δ 24 n - 40 * δ 30 n - 104 * δ 42 n - 546 * δ 60 n
    - 240 * δ 84 n - 144 * δ 90 n - 240 * δ 120 n - 144 * δ 210 n)

/-- The number of points outside the circle on exactly `k ≥ 3` lines (Paper I, Theorem 1.1 (3)). -/
def xk (k n : ℕ) : ℚ :=
  match k with
  | 3 => n * (3 / 16 * n ^ 2 - 2 * n + 13 / 4 + 7 / 4 * δ 4 n + (17 * n / 6 - 15) * δ 6 n - 19 * δ 12 n
      - 34 * δ 18 n - 30 * δ 24 n - 37 * δ 30 n - 4 * δ 42 n + 136 * δ 60 n + 108 * δ 84 n
      + 72 * δ 90 n + 108 * δ 120 n + 72 * δ 210 n)
  | 4 => n * ((11 * n / 12 - 11 / 2) * δ 6 n - 9 / 2 * δ 12 n - 8 * δ 18 n + 2 * δ 24 n + 4 * δ 30 n
      + 8 * δ 42 n + 50 * δ 60 n - 6 * δ 84 n - 6 * δ 120 n)
  | 5 => n * ((n / 4 - 3 / 2) * δ 6 n - 3 / 2 * δ 12 n - 2 * δ 24 n + 2 * δ 30 n + 8 * δ 42 n
      + 6 * δ 84 n + 6 * δ 120 n)
  | 6 => n * (4 * δ 30 n - 4 * δ 60 n)
  | 7 => n * (δ 30 n + 4 * δ 60 n)
  | _ => 0

/-- Values from an exact enumeration of the points (the scripts in `verify/`), as a check of the
transcription of `X` and `xk`. -/
example : X 4 = 0 ∧ X 6 = 18 ∧ X 12 = 588 ∧ X 30 = 34830 ∧ xk 3 30 = 4350 ∧ xk 4 30 = 780 ∧
    xk 5 30 = 240 ∧ xk 6 30 = 120 ∧ xk 7 30 = 30 ∧ xk 3 12 = 96 ∧ xk 4 12 = 12 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num [X, xk, δ]

/-- **Parts (2) and (3) of the main theorem of Paper I.** For every even `n ≥ 4`, the number of
intersection points outside the circle is `X n`; for `k ≥ 3`, the number of those on exactly `k`
lines is `xk k n` (in particular `0` for `k ≥ 8`); and the number of those on exactly two lines is
`X n - Σ_{k=3}^{7} xk k n`. -/
def ExteriorStatement : Prop :=
  ∀ n : ℕ, 4 ≤ n → Even n →
    ((extPoints n).ncard : ℚ) = X n ∧
    (∀ k, 3 ≤ k → ((extPointsOn n k).ncard : ℚ) = xk k n) ∧
    ((extPointsOn n 2).ncard : ℚ) = X n - ∑ k ∈ Finset.Icc 3 7, xk k n

end PolygonLines
