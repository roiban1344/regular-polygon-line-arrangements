import PolygonLines.Galois

/-!
# Points outside the circle

For points `a ≠ b` of the unit circle and `z = a + t (b - a)` on the line through them,
`‖z‖² - 1 = t (t - 1) ‖b - a‖²` (`normSq_sub_one`): `z` lies outside the circle exactly when it lies
outside the segment `[a, b]`.

If `P` lies outside the circle, the *polar* line of `P` is `{z : Re (z P̄) = 1}`. The two points where a
line through `P` meets the circle lie on opposite sides of the polar (`polar_mul_neg`). The points of
the circle with `Re (z P̄) > 1` form an arc (the arc seen from `P`), and so every line through `P`
joins this arc to the complementary one. This gives the nested order of the lines through `P`
(Lemma 5.1 of Paper I).
-/

namespace PolygonLines

open Complex ComplexConjugate

lemma re_mul_conj_le_one {a b : ℂ} (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) : (a * conj b).re ≤ 1 := by
  have h := Complex.re_le_norm (a * conj b)
  rw [norm_mul, Complex.norm_conj, ha, hb, mul_one] at h
  exact h

lemma normSq_sub_of_norm_one {a b : ℂ} (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) :
    normSq (b - a) = 2 - 2 * (a * conj b).re := by
  have ha' : normSq a = 1 := by rw [normSq_eq_norm_sq, ha, one_pow]
  have hb' : normSq b = 1 := by rw [normSq_eq_norm_sq, hb, one_pow]
  rw [normSq_apply] at ha' hb' ⊢
  simp only [sub_re, sub_im, mul_re, conj_re, conj_im]
  nlinarith [ha', hb']

/-- `‖z‖² - 1 = t (t - 1) ‖b - a‖²` for `z = a + t (b - a)`. -/
lemma normSq_sub_one {a b : ℂ} (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (t : ℝ) :
    normSq (a + t * (b - a)) - 1 = t * (t - 1) * normSq (b - a) := by
  have ha' : normSq a = 1 := by rw [normSq_eq_norm_sq, ha, one_pow]
  have hb' : normSq b = 1 := by rw [normSq_eq_norm_sq, hb, one_pow]
  simp only [normSq_apply] at ha' hb' ⊢
  simp only [add_re, add_im, mul_re, mul_im, ofReal_re, ofReal_im, sub_re, sub_im, zero_mul,
    sub_zero, add_zero]
  linear_combination (1 - t) * ha' + t * hb'

/-- The two points where a line through a point `P` outside the circle meets the circle lie on
opposite sides of the polar of `P`. -/
lemma polar_mul_neg {a b : ℂ} (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (hab : a ≠ b) (s : ℝ)
    (hP : 1 < ‖a + s * (b - a)‖) :
    ((a * conj (a + s * (b - a))).re - 1) * ((b * conj (a + s * (b - a))).re - 1) < 0 := by
  set c := (a * conj b).re with hc
  have hc1 : c < 1 := by
    rcases (re_mul_conj_le_one ha hb).lt_or_eq with h | h
    · exact h
    · exfalso
      have h2 := normSq_sub_of_norm_one ha hb
      have hc' : c = 1 := h
      rw [← hc, hc'] at h2
      have : b - a = 0 := normSq_eq_zero.mp (by linarith)
      exact hab (sub_eq_zero.mp this).symm
  have hn : normSq (b - a) = 2 - 2 * c := normSq_sub_of_norm_one ha hb
  have hP2 : 1 < normSq (a + s * (b - a)) := by
    rw [normSq_eq_norm_sq]
    nlinarith [norm_nonneg (a + s * (b - a))]
  have hs : 0 < s * (s - 1) := by
    have := normSq_sub_one ha hb s
    rw [hn] at this
    nlinarith
  have ha' : normSq a = 1 := by rw [normSq_eq_norm_sq, ha, one_pow]
  have hb' : normSq b = 1 := by rw [normSq_eq_norm_sq, hb, one_pow]
  have e1 : (a * conj (a + s * (b - a))).re - 1 = s * (c - 1) := by
    rw [normSq_apply] at ha'
    simp only [hc, map_add, map_mul, map_sub, conj_ofReal, mul_re, add_re, sub_re, add_im,
      sub_im, mul_im, conj_re, conj_im, ofReal_re, ofReal_im]
    linear_combination (1 - s) * ha'
  have e2 : (b * conj (a + s * (b - a))).re - 1 = (1 - s) * (c - 1) := by
    rw [normSq_apply] at hb'
    simp only [hc, map_add, map_mul, map_sub, conj_ofReal, mul_re, add_re, sub_re, add_im,
      sub_im, mul_im, conj_re, conj_im, ofReal_re, ofReal_im]
    linear_combination s * hb'
  rw [e1, e2]
  have : 0 < (c - 1) ^ 2 := by nlinarith
  nlinarith

/-- The point where the lines through `a, b` and through `c, d` meet: `‖z‖² - 1` is
`-(a - c)(a - d)(b - c)(b - d) / (a b - c d)²`. -/
lemma normSq_inter_sub_one {a b c d z : ℂ} (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (hc : ‖c‖ = 1)
    (hd : ‖d‖ = 1) (hab : a ≠ b) (hcd : c ≠ d) (h : a * b ≠ c * d)
    (h1 : z ∈ lineThrough a b) (h2 : z ∈ lineThrough c d) :
    ((normSq z : ℝ) : ℂ) - 1 = -((a - c) * (a - d) * (b - c) * (b - d)) / (a * b - c * d) ^ 2 := by
  rw [mem_lineThrough_iff ha hb hab] at h1
  rw [mem_lineThrough_iff hc hd hcd] at h2
  have h' : a * b - c * d ≠ 0 := sub_ne_zero.mpr h
  have hw : conj z = (a + b - c - d) / (a * b - c * d) := by
    rw [eq_div_iff h']
    linear_combination h1 - h2
  have hz : z = a + b - a * b * conj z := by linear_combination h1
  have hzz : conj z * z = conj z * (a + b - a * b * conj z) := by rw [← hz]
  rw [Complex.normSq_eq_conj_mul_self, hzz, hw]
  field_simp
  ring

/-- `e^{iα} - e^{iγ} = 2 i sin((α - γ)/2) e^{i(α + γ)/2}`. -/
lemma exp_sub_exp (α γ : ℝ) : exp (α * I) - exp (γ * I) =
    2 * I * Real.sin ((α - γ) / 2) * exp ((α + γ) / 2 * I) := by
  have e1 : exp (α * I) = exp ((α + γ) / 2 * I) * exp ((α - γ) / 2 * I) := by
    rw [← Complex.exp_add]; congr 1; ring
  have e2 : exp (γ * I) = exp ((α + γ) / 2 * I) * exp (-((α - γ) / 2) * I) := by
    rw [← Complex.exp_add]; congr 1; ring
  rw [e1, e2, Complex.ofReal_sin, Complex.sin]
  push_cast
  ring_nf
  simp only [Complex.I_sq]
  ring

/-- For four points `e^{iα}, e^{iβ}, e^{iγ}, e^{iδ}` of the circle, the quantity of
`normSq_inter_sub_one` is `4 S / sin²((α + β - γ - δ)/2)` with
`S = sin((α-γ)/2) sin((α-δ)/2) sin((β-γ)/2) sin((β-δ)/2)`. -/
lemma inter_expr_angles (α β γ δ : ℝ) :
    -((exp (α * I) - exp (γ * I)) * (exp (α * I) - exp (δ * I)) * (exp (β * I) - exp (γ * I)) *
        (exp (β * I) - exp (δ * I))) / (exp (α * I) * exp (β * I) - exp (γ * I) * exp (δ * I)) ^ 2 =
      ((4 * (Real.sin ((α - γ) / 2) * Real.sin ((α - δ) / 2) * Real.sin ((β - γ) / 2) *
        Real.sin ((β - δ) / 2)) / Real.sin ((α + β - γ - δ) / 2) ^ 2 : ℝ) : ℂ) := by
  have hab : exp (α * I) * exp (β * I) = exp ((α + β : ℝ) * I) := by
    rw [← Complex.exp_add]; push_cast; ring_nf
  have hcd : exp (γ * I) * exp (δ * I) = exp ((γ + δ : ℝ) * I) := by
    rw [← Complex.exp_add]; push_cast; ring_nf
  rw [hab, hcd, exp_sub_exp, exp_sub_exp, exp_sub_exp, exp_sub_exp, exp_sub_exp]
  by_cases hs : Real.sin ((((α + β : ℝ)) - (γ + δ)) / 2) = 0
  · have hs' : Real.sin ((α + β - γ - δ) / 2) = 0 := by rw [← hs]; ring_nf
    simp [hs, hs', pow_two]
  · have hs' : Real.sin ((α + β - γ - δ) / 2) ≠ 0 := by
      intro h; apply hs; rw [← h]; ring_nf
    have hE : ∀ x : ℝ, exp (x * I) ≠ 0 := fun x => Complex.exp_ne_zero _
    push_cast
    have key : ((α + β - (γ + δ)) / 2 : ℂ) = (α + β - γ - δ) / 2 := by ring
    rw [key]
    have he : exp ((↑α + ↑β + (↑γ + ↑δ)) / 2 * I) ^ 2 =
        exp ((α + γ) / 2 * I) * exp ((α + δ) / 2 * I) * exp ((β + γ) / 2 * I) *
          exp ((β + δ) / 2 * I) := by
      rw [← Complex.exp_nat_mul, ← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add]
      congr 1; push_cast; ring
    have hsC : (Complex.sin ((α + β - γ - δ) / 2)) ≠ 0 := by
      rw [← Complex.ofReal_ofNat, ← Complex.ofReal_add, ← Complex.ofReal_sub, ← Complex.ofReal_sub,
        ← Complex.ofReal_div, ← Complex.ofReal_sin]
      exact_mod_cast hs'
    field_simp
    have hprod : cexp (I * (↑α + ↑γ) / 2) * cexp (I * (↑α + ↑δ) / 2) * cexp (I * (↑β + ↑γ) / 2) *
        cexp (I * (↑β + ↑δ) / 2) = cexp (I * (↑α + ↑β + (↑γ + ↑δ)) / 2) ^ 2 := by
      rw [← Complex.exp_nat_mul, ← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add]
      congr 1; push_cast; ring
    rw [Complex.I_sq]
    linear_combination (4 * Complex.sin ((↑α - ↑γ) / 2) * Complex.sin ((↑α - ↑δ) / 2) *
      Complex.sin ((↑β - ↑γ) / 2) * Complex.sin ((↑β - ↑δ) / 2)) * hprod

lemma vertex_eq_exp (n k : ℕ) : vertex n k = exp (((2 * Real.pi * k / n : ℝ)) * I) := by
  rw [vertex]; congr 1; push_cast; ring

lemma norm_vertex {n : ℕ} (k : ℕ) : ‖vertex n k‖ = 1 := by
  rw [vertex_eq_exp, Complex.norm_exp_ofReal_mul_I]

/-- `sin (π (i - k) / n)` has the sign of `i - k` for indices below `n`. -/
lemma sin_mul_sub_pos {n i k : ℕ} (hi : i < n) (hk : k < n) (hik : i ≠ k) :
    0 < Real.sin (Real.pi * ((i : ℝ) - k) / n) * ((i : ℝ) - k) := by
  have hn : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hi' : (i : ℝ) < n := by exact_mod_cast hi
  have hk' : (k : ℝ) < n := by exact_mod_cast hk
  rcases lt_or_gt_of_ne hik with h | h
  · have h' : (i : ℝ) < k := by exact_mod_cast h
    have hneg : Real.sin (Real.pi * ((i : ℝ) - k) / n) < 0 := by
      apply Real.sin_neg_of_neg_of_neg_pi_lt
      · apply div_neg_of_neg_of_pos _ hn
        exact mul_neg_of_pos_of_neg Real.pi_pos (by linarith)
      · rw [lt_div_iff₀ hn]
        nlinarith [Real.pi_pos, (show (0 : ℝ) ≤ i from Nat.cast_nonneg i)]
    exact mul_pos_of_neg_of_neg hneg (by linarith)
  · have h' : (k : ℝ) < i := by exact_mod_cast h
    have hpos : 0 < Real.sin (Real.pi * ((i : ℝ) - k) / n) := by
      apply Real.sin_pos_of_pos_of_lt_pi
      · exact div_pos (mul_pos Real.pi_pos (by linarith)) hn
      · rw [div_lt_iff₀ hn]
        nlinarith [Real.pi_pos, (show (0 : ℝ) ≤ k from Nat.cast_nonneg k)]
    exact mul_pos hpos (by linarith)

/-- **Exterior intersection points.** The lines through the vertices `i, j` and `k, l` (indices
below `n`, `i ≠ j`, `k ≠ l`, not parallel) meet outside the circle if and only if
`(i - k)(i - l)(j - k)(j - l) > 0`, that is, the four indices are distinct and the pairs do not
separate each other. -/
theorem one_lt_norm_iff {n i j k l : ℕ} (hi : i < n) (hj : j < n) (hk : k < n) (hl : l < n)
    (hij : i ≠ j) (hkl : k ≠ l)
    (hpar : vertex n i * vertex n j ≠ vertex n k * vertex n l) {z : ℂ}
    (h1 : z ∈ lineThrough (vertex n i) (vertex n j))
    (h2 : z ∈ lineThrough (vertex n k) (vertex n l)) :
    1 < ‖z‖ ↔ 0 < ((i : ℝ) - k) * ((i : ℝ) - l) * ((j : ℝ) - k) * ((j : ℝ) - l) := by
  have hn : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hinj : ∀ {a b : ℕ}, a < n → b < n → a ≠ b → vertex n a ≠ vertex n b := by
    intro a b ha hb hab h
    rw [vertex_eq_pow, vertex_eq_pow] at h
    exact hab ((Complex.isPrimitiveRoot_exp n (by omega)).pow_inj ha hb h)
  have key := normSq_inter_sub_one (norm_vertex i) (norm_vertex j) (norm_vertex k) (norm_vertex l)
    (hinj hi hj hij) (hinj hk hl hkl) hpar h1 h2
  simp only [vertex_eq_exp] at key
  rw [inter_expr_angles] at key
  have e : ∀ x y : ℕ, (2 * Real.pi * x / n - 2 * Real.pi * y / n) / 2 =
      Real.pi * ((x : ℝ) - y) / n := by
    intro x y; field_simp
  have e2 : (2 * Real.pi * i / n + 2 * Real.pi * j / n - 2 * Real.pi * k / n -
      2 * Real.pi * l / n) / 2 = Real.pi * ((i : ℝ) + j - k - l) / n := by
    field_simp
  set S := Real.sin (Real.pi * ((i : ℝ) - k) / n) * Real.sin (Real.pi * ((i : ℝ) - l) / n) *
      Real.sin (Real.pi * ((j : ℝ) - k) / n) * Real.sin (Real.pi * ((j : ℝ) - l) / n) with hSdef
  set D := Real.sin (Real.pi * ((i : ℝ) + j - k - l) / n) with hD
  have key' : normSq z - 1 = 4 * S / D ^ 2 := by
    have := congrArg Complex.re key
    simp only [Complex.sub_re, Complex.ofReal_re, Complex.one_re] at this
    rw [this, e, e, e, e, e2]
  have hD0 : D ≠ 0 := by
    intro h0
    apply hpar
    simp only [vertex_eq_exp]
    rw [← sub_eq_zero, ← Complex.exp_add, ← Complex.exp_add, ← add_mul, ← add_mul,
      ← Complex.ofReal_add, ← Complex.ofReal_add, exp_sub_exp]
    have : ((2 * Real.pi * i / n + 2 * Real.pi * j / n) -
        (2 * Real.pi * k / n + 2 * Real.pi * l / n)) / 2 = Real.pi * ((i : ℝ) + j - k - l) / n := by
      rw [← e2]; ring
    rw [this, ← hD, h0]
    simp
  have hD2 : 0 < D ^ 2 := by positivity
  have hnorm : 1 < ‖z‖ ↔ 0 < normSq z - 1 := by
    rw [Complex.normSq_eq_norm_sq, sub_pos]
    constructor
    · intro h; nlinarith
    · intro h
      by_contra h'
      push Not at h'
      nlinarith [norm_nonneg z]
  rw [hnorm, key', mul_div_assoc, mul_pos_iff_of_pos_left (by norm_num : (0 : ℝ) < 4),
    div_pos_iff_of_pos_right hD2]
  by_cases hd : i ≠ k ∧ i ≠ l ∧ j ≠ k ∧ j ≠ l
  · obtain ⟨h1', h2', h3', h4'⟩ := hd
    have p1 := sin_mul_sub_pos hi hk h1'
    have p2 := sin_mul_sub_pos hi hl h2'
    have p3 := sin_mul_sub_pos hj hk h3'
    have p4 := sin_mul_sub_pos hj hl h4'
    have hSP : 0 < S * (((i : ℝ) - k) * ((i : ℝ) - l) * ((j : ℝ) - k) * ((j : ℝ) - l)) := by
      have := mul_pos (mul_pos (mul_pos p1 p2) p3) p4
      rw [hSdef]
      linarith [this]
    constructor
    · intro hS
      exact (pos_iff_pos_of_mul_pos hSP).mp hS
    · intro hP
      exact (pos_iff_pos_of_mul_pos hSP).mpr hP
  · have hzero : ((i : ℝ) - k) * ((i : ℝ) - l) * ((j : ℝ) - k) * ((j : ℝ) - l) = 0 ∧ S = 0 := by
      push Not at hd
      by_cases a1 : i = k
      · subst a1; simp [hSdef]
      by_cases a2 : i = l
      · subst a2; simp [hSdef]
      by_cases a3 : j = k
      · subst a3; simp [hSdef]
      have a4 := hd a1 a2 a3
      subst a4; simp [hSdef]
    rw [hzero.1, hzero.2]

end PolygonLines
