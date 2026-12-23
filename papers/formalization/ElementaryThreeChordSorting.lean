import Mathlib.Tactic

/-!
# The two clusters of a three-chord angle relation

The interior arc inequalities partition six auxiliary directions into
two disjoint circular intervals. Reflecting a chosen direction in each
cluster separates the other two members of each cluster. This gives the
3 × 3 choices for the exterior construction.
-/

namespace ElementaryThreeChordSorting

/-- Each of three signed directions lies strictly between the negation
and the positive sum of its cluster. -/
theorem cluster_bounds (a b c : ℚ)
    (hab : 0 < a+b) (hac : 0 < a+c) (hbc : 0 < b+c) :
    -(a+b+c) < a ∧ a < a+b+c := by
  constructor <;> linarith

/-- The reflected chosen member lies before both remaining members.
The same holds for the reflected members when two are chosen. -/
theorem reflected_precedes (a b c : ℚ)
    (hab : 0 < a+b) (hac : 0 < a+c) (hbc : 0 < b+c) :
    -a < b ∧ -a < c ∧ -b < c := by
  constructor
  · linarith
  constructor <;> linarith

/-- If one direction is chosen from each cluster, the two reflected
directions separate the other four into two on either side. The order
within each pair is immaterial. Angles are in half-turn units. -/
theorem two_clusters (a₁ a₂ a₃ b₁ b₂ b₃ : ℚ)
    (ha12 : 0 < a₁+a₂) (ha13 : 0 < a₁+a₃) (ha23 : 0 < a₂+a₃)
    (hb12 : 0 < b₁+b₂) (hb13 : 0 < b₁+b₃) (hb23 : 0 < b₂+b₃)
    (hsum : a₁+a₂+a₃+b₁+b₂+b₃ = 1) :
    let A := a₁+a₂+a₃;
    -A < -a₁ ∧ -a₁ < a₂ ∧ -a₁ < a₃ ∧ a₂ < A ∧ a₃ < A ∧
    A < 1-b₁ ∧ 1-b₁ < 1+b₂ ∧ 1-b₁ < 1+b₃ ∧
    1+b₂ < 2-A ∧ 1+b₃ < 2-A := by
  dsimp
  exact ⟨by linarith, by linarith, by linarith, by linarith, by linarith,
    by linarith, by linarith, by linarith, by linarith, by linarith⟩

/-- The three auxiliary directions nearest zero are precisely the
interior first cluster. -/
theorem separation (a b c p q r : ℚ)
    (ha : 0 < a+b) (hb : 0 < a+c) (hc : 0 < b+c)
    (hp : 0 < p+q) (hq : 0 < p+r) (hr : 0 < q+r)
    (hs : a+b+c+p+q+r = 1) :
    |a| < a+b+c ∧ a+b+c < 1+p ∧ 1+p < 2-(a+b+c) := by
  rw [abs_lt]
  exact ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩

/-- The exterior inverse arc map is the consecutive gaps of one auxiliary
circle in the order (g₁,g₄,g₃,g₂,g₅,g₆). -/
theorem exterior_sorting (x₁ x₂ x₃ x₄ x₅ x₆ : ℚ)
    (h : x₁+x₂+x₃+x₄+x₅+x₆ = 0) :
    let g₁ := -(x₁+x₄)/2
    let g₃ := (x₆-x₅)/2
    let g₅ := (x₂+x₃)/2
    let g₂ := ((x₂-x₃)/2-g₁-g₃)/2
    let g₄ := ((x₄-x₁)/2-g₃-g₅)/2
    let g₆ := 1-(g₁+g₂+g₃+g₄+g₅)
    2*g₁ = -x₄-x₁ ∧ 2*g₄ = x₅-(-x₄) ∧
    2*g₃ = x₆-x₅ ∧ 2*g₂ = -x₃-x₆ ∧
    2*g₅ = x₂-(-x₃) ∧ 2*g₆ = 2+x₁-x₂ := by
  dsimp
  exact ⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith⟩

/-- Moving the cut past two positive directions and one reflected
direction changes the signed sum by 2. Exactly one cut of the two can
be translated by a full turn to give sum zero. -/
theorem unique_cut (s : ℤ) (he : 2 ∣ s) :
    (4 ∣ s ∧ ¬ 4 ∣ s+2) ∨ (¬ 4 ∣ s ∧ 4 ∣ s+2) := by
  omega

#print axioms two_clusters
#print axioms separation
#print axioms exterior_sorting
#print axioms unique_cut

end ElementaryThreeChordSorting
