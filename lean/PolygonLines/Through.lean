import PolygonLines.Nested

/-!
# The chords through a point outside the circle

For a point `P` outside the circle, `σ_P x = Re (v_x P̄) - 1` is the signed position of the vertex
`v_x` relative to the polar of `P`. The chords whose lines pass through `P`:

* have one end on each side of the polar (`sigma_mul_neg`);
* share no end (`eq_of_through_common`);
* do not cross (`not_sep_of_through`);

and `σ_P` does not alternate in sign along four vertices (`noAlt_sigma`). So the chords through `P`,
oriented from the end with `σ_P > 0`, satisfy `Oriented`.
-/

namespace PolygonLines

open Complex ComplexConjugate

/-- The line through the vertices `x` and `y` of the regular `n`-gon. -/
noncomputable def L (n x y : ℕ) : Set ℂ := lineThrough (vertex n x) (vertex n y)

/-- The signed position of the vertex `x` relative to the polar of `P`. -/
noncomputable def sigma (n : ℕ) (P : ℂ) (x : ℕ) : ℝ := (vertex n x * conj P).re - 1

lemma sigma_mul_neg {n x y : ℕ} (hx : x < n) (hy : y < n) (hxy : x ≠ y) {P : ℂ}
    (hP : 1 < ‖P‖) (h : P ∈ L n x y) : sigma n P x * sigma n P y < 0 := by
  obtain ⟨s, rfl⟩ := h
  exact polar_mul_neg (norm_vertex x) (norm_vertex y) (vertex_injective hx hy hxy) s hP

lemma noAlt_sigma (n : ℕ) (P : ℂ) : NoAlt n (sigma n P) := by
  intro p q r s hpq hqr hrs hs hA
  rcases hA with ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩
  · exact no_alternation hpq hqr hrs hs P 1 h1 h3 h2 h4
  · refine no_alternation hpq hqr hrs hs (-P) (-1) ?_ ?_ ?_ ?_ <;>
      simp only [sigma, map_neg, mul_neg, neg_re] at * <;> linarith

/-- Two lines through a vertex and a point outside the circle are equal: chords through such a point
share no end. -/
lemma eq_of_through_common {n x y y' : ℕ} (hx : x < n) (hy : y < n) (hy' : y' < n) (hxy : x ≠ y)
    (hxy' : x ≠ y') {P : ℂ} (hP : 1 < ‖P‖) (h1 : P ∈ L n x y) (h2 : P ∈ L n x y') : y = y' := by
  by_contra hne
  have hva := norm_vertex (n := n) x
  rw [L, mem_lineThrough_iff hva (norm_vertex y) (vertex_injective hx hy hxy)] at h1
  rw [L, mem_lineThrough_iff hva (norm_vertex y') (vertex_injective hx hy' hxy')] at h2
  have hb : vertex n y - vertex n y' ≠ 0 := sub_ne_zero.mpr (vertex_injective hy hy' hne)
  have key : vertex n x * conj P = 1 := by
    have : vertex n x * conj P * (vertex n y - vertex n y') = 1 * (vertex n y - vertex n y') := by
      linear_combination h1 - h2
    exact mul_right_cancel₀ hb this
  have hP1 : ‖P‖ = 1 := by
    have := congrArg norm key
    rwa [norm_mul, hva, one_mul, Complex.norm_conj, norm_one] at this
  linarith

/-- `r` lies between `p` and `q` exactly when `(p - r)(q - r) < 0`. -/
lemma btw_iff {p q r : ℕ} : Btw p q r ↔ ((p : ℝ) - r) * ((q : ℝ) - r) < 0 := by
  unfold Btw
  constructor
  · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
    · have : (p : ℝ) < r := by exact_mod_cast h1
      have : (r : ℝ) < q := by exact_mod_cast h2
      nlinarith
    · have : (q : ℝ) < r := by exact_mod_cast h1
      have : (r : ℝ) < p := by exact_mod_cast h2
      nlinarith
  · intro h
    rcases lt_trichotomy p r with h1 | h1 | h1 <;> rcases lt_trichotomy q r with h2 | h2 | h2
    · have : (p : ℝ) < r := by exact_mod_cast h1
      have : (q : ℝ) < r := by exact_mod_cast h2
      nlinarith
    · subst h2; simp at h
    · exact Or.inl ⟨h1, h2⟩
    · subst h1; simp at h
    · subst h1; simp at h
    · subst h1; simp at h
    · exact Or.inr ⟨h2, h1⟩
    · subst h2; simp at h
    · have : (r : ℝ) < p := by exact_mod_cast h1
      have : (r : ℝ) < q := by exact_mod_cast h2
      nlinarith

/-- Chords through a point outside the circle do not cross. -/
lemma not_sep_of_through {n x y x' y' : ℕ} (hx : x < n) (hy : y < n) (hx' : x' < n) (hy' : y' < n)
    (hxy : x ≠ y) (hxy' : x' ≠ y') (hne : (x, y) ≠ (x', y')) (hne' : (x, y) ≠ (y', x'))
    {P : ℂ} (hP : 1 < ‖P‖) (h1 : P ∈ L n x y) (h2 : P ∈ L n x' y') : ¬Sep x y x' y' := by
  -- the four ends are distinct
  have d1 : x ≠ x' := fun h => by
    subst h; exact hne (by rw [eq_of_through_common hx hy hy' hxy hxy' hP h1 h2])
  have d2 : x ≠ y' := fun h => by
    subst h
    have h2' : P ∈ L n x x' := by
      rw [L] at h2 ⊢; obtain ⟨t, ht⟩ := h2; exact ⟨1 - t, by rw [ht]; push_cast; ring⟩
    exact hne' (by rw [eq_of_through_common hx hy hx' hxy hxy'.symm hP h1 h2'])
  have d3 : y ≠ x' := fun h => by
    subst h
    have h1' : P ∈ L n y x := by
      rw [L] at h1 ⊢; obtain ⟨t, ht⟩ := h1; exact ⟨1 - t, by rw [ht]; push_cast; ring⟩
    exact hne' (by rw [eq_of_through_common hy hx hy' hxy.symm hxy' hP h1' h2])
  have d4 : y ≠ y' := fun h => by
    subst h
    have h1' : P ∈ L n y x := by
      rw [L] at h1 ⊢; obtain ⟨t, ht⟩ := h1; exact ⟨1 - t, by rw [ht]; push_cast; ring⟩
    have h2' : P ∈ L n y x' := by
      rw [L] at h2 ⊢; obtain ⟨t, ht⟩ := h2; exact ⟨1 - t, by rw [ht]; push_cast; ring⟩
    exact hne (by rw [eq_of_through_common hy hx hx' hxy.symm hxy'.symm hP h1' h2'])
  -- the lines are not parallel, since they meet and are different
  have hpar : vertex n x * vertex n y ≠ vertex n x' * vertex n y' := by
    rw [L] at h1 h2
    have := (exists_mem_inter_iff (norm_vertex x) (norm_vertex y) (norm_vertex x')
      (norm_vertex y') (vertex_injective hx hy hxy) (vertex_injective hx' hy' hxy')
      (fun h => d1 (by_contra fun hh => vertex_injective hx hx' hh h.1))
      (fun h => d2 (by_contra fun hh => vertex_injective hx hy' hh h.1))).mp ⟨P, h1, h2⟩
    exact this
  have hpos := (one_lt_norm_iff hx hy hx' hy' hxy hxy' hpar h1 h2).mp hP
  intro hS
  unfold Sep at hS
  rw [btw_iff, btw_iff] at hS
  apply hS
  constructor
  · intro h
    by_contra h'
    push Not at h'
    nlinarith
  · intro h
    by_contra h'
    push Not at h'
    nlinarith

end PolygonLines
