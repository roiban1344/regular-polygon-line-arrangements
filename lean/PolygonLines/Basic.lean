import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Data.Set.Card

/-!
# The complete line arrangement of a regular polygon

The plane is `ℂ`. The vertices of the regular `n`-gon are the `n`-th roots of unity
`vertex n k = exp (2πik/n)`, and for every pair of distinct vertices we draw the whole line
through them (not only the segment). An *intersection point* is a point of the plane that lies
on at least two of these lines. This file states the count of intersection points for even `n`
(OEIS A146212).
-/

namespace PolygonLines

open Complex

/-- The `k`-th vertex of the regular `n`-gon inscribed in the unit circle. -/
noncomputable def vertex (n k : ℕ) : ℂ := exp (2 * Real.pi * I * k / n)

/-- The real line through two points of the plane. -/
def lineThrough (a b : ℂ) : Set ℂ := {z | ∃ t : ℝ, z = a + t * (b - a)}

/-- A chord of the regular `n`-gon: a pair of vertex indices `i < j`. -/
def Chord (n : ℕ) := {p : Fin n × Fin n // p.1 < p.2}

/-- The line through the two endpoints of a chord. -/
noncomputable def Chord.line {n : ℕ} (c : Chord n) : Set ℂ :=
  lineThrough (vertex n c.1.1) (vertex n c.1.2)

/-- The points of the plane that lie on the lines of two different chords. -/
def intersectionPoints (n : ℕ) : Set ℂ :=
  {z | ∃ c d : Chord n, c ≠ d ∧ z ∈ c.line ∧ z ∈ d.line}

/-- `δ m n = 1` if `m` divides `n`, and `0` otherwise. -/
def δ (m n : ℕ) : ℚ := if m ∣ n then 1 else 0

/-- The number of intersection points for even `n ≥ 4`. -/
def V (n : ℕ) : ℚ :=
  (3 * n ^ 4 - 35 * n ^ 3 + 186 * n ^ 2 - 232 * n + 24) / 24
    - 5 * n * δ 4 n - 4 * n * (15 * n - 86) / 3 * δ 6 n
    + 116 * n * δ 12 n + 168 * n * δ 18 n + 103 * n * δ 24 n - 78 * n * δ 30 n
    - 186 * n * δ 42 n - 876 * n * δ 60 n - 384 * n * δ 84 n - 240 * n * δ 90 n
    - 384 * n * δ 120 n - 240 * n * δ 210 n

/-- **The main statement of Paper I** (not yet formalized; stated here so that its meaning is fixed).
For every even `n ≥ 4`, the lines through the pairs of vertices of the regular `n`-gon meet in
exactly `V n` points. -/
def MainStatement : Prop :=
  ∀ n : ℕ, 4 ≤ n → Even n → ((intersectionPoints n).ncard : ℚ) = V n

/-- Values from OEIS A146212, as a check of the transcription of `V`. -/
example : V 4 = 5 ∧ V 6 = 37 ∧ V 12 = 901 ∧ V 30 = 51661 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> norm_num [V, δ]

end PolygonLines
