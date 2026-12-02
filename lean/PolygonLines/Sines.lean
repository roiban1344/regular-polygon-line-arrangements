import PolygonLines.Exterior

/-!
# Three concurrent lines and a sum of six sines

For the lines through the vertices `i₁, j₁`, `i₂, j₂`, `i₃, j₃` (the first two not parallel), the
condition of `concurrent_iff` is `a b (c + d - e - f) + c d (e + f - a - b) + e f (a + b - c - d) = 0`
with `a = v_{i₁}, …, f = v_{j₃}`. This expression is `2 i e^{iπS/n} ∑_{r=1}^{6} sin (π m_r / n)`
(`concurrency_expr`), where `S` is the sum of the six indices and, with `s_k = i_k + j_k`,
`d_k = i_k - j_k`,

  `m = (s₃ - s₂ + d₁, s₃ - s₂ - d₁, s₁ - s₃ + d₂, s₁ - s₃ - d₂, s₂ - s₁ + d₃, s₂ - s₁ - d₃)`

(Paper I, Section 2). So the lines are concurrent if and only if `∑ sin (π m_r / n) = 0`
(`concurrent_iff_sin`).
-/

namespace PolygonLines

open Complex

/-- The six numbers `m_r` of three chords. -/
def mVec (i₁ j₁ i₂ j₂ i₃ j₃ : ℕ) : Fin 6 → ℤ :=
  ![((i₃ + j₃ : ℕ) : ℤ) - (i₂ + j₂ : ℕ) + ((i₁ : ℤ) - j₁),
    ((i₃ + j₃ : ℕ) : ℤ) - (i₂ + j₂ : ℕ) - ((i₁ : ℤ) - j₁),
    ((i₁ + j₁ : ℕ) : ℤ) - (i₃ + j₃ : ℕ) + ((i₂ : ℤ) - j₂),
    ((i₁ + j₁ : ℕ) : ℤ) - (i₃ + j₃ : ℕ) - ((i₂ : ℤ) - j₂),
    ((i₂ + j₂ : ℕ) : ℤ) - (i₁ + j₁ : ℕ) + ((i₃ : ℤ) - j₃),
    ((i₂ + j₂ : ℕ) : ℤ) - (i₁ + j₁ : ℕ) - ((i₃ : ℤ) - j₃)]

lemma vertex_eq_w_pow (n k : ℕ) : vertex n k = exp (Real.pi / n * I) ^ (2 * k) := by
  rw [vertex, ← Complex.exp_nat_mul]
  congr 1
  push_cast
  ring

lemma w_pow_eq (n P : ℕ) : exp (Real.pi / n * I) ^ P = exp (((Real.pi * P / n : ℝ)) * I) := by
  rw [← Complex.exp_nat_mul]
  congr 1
  push_cast
  ring

/-- `w^P - w^Q = 2 i sin (π (P - Q) / (2n)) e^{iπ(P + Q)/(2n)}` for `w = e^{iπ/n}`. -/
lemma w_pow_sub (n P Q : ℕ) :
    exp (Real.pi / n * I) ^ P - exp (Real.pi / n * I) ^ Q =
      2 * I * Real.sin (Real.pi * ((P : ℝ) - Q) / (2 * n)) *
        exp (((Real.pi * ((P : ℝ) + Q) / (2 * n) : ℝ)) * I) := by
  rw [w_pow_eq, w_pow_eq, exp_sub_exp]
  congr 3
  · congr 1; ring
  · push_cast; ring

lemma pair_term (n P Q S : ℕ) (m : ℤ) (hm : (P : ℤ) - Q = 2 * m) (hS : P + Q = 2 * S) :
    exp (Real.pi / n * I) ^ P - exp (Real.pi / n * I) ^ Q =
      2 * I * exp (((Real.pi * (S : ℝ) / n : ℝ)) * I) * (Real.sin (Real.pi * (m : ℝ) / n) : ℂ) := by
  rw [w_pow_sub]
  have h1 : ((P : ℝ) - Q) = 2 * (m : ℝ) := by exact_mod_cast hm
  have h2 : ((P : ℝ) + Q) = 2 * (S : ℝ) := by exact_mod_cast hS
  rw [h1, h2]
  rcases Nat.eq_zero_or_pos n with hn | hn
  · subst hn; simp
  · have hn' : (n : ℝ) ≠ 0 := by positivity
    rw [show Real.pi * (2 * (m : ℝ)) / (2 * n) = Real.pi * m / n by field_simp,
      show Real.pi * (2 * (S : ℝ)) / (2 * n) = Real.pi * S / n by field_simp]
    ring

/-- The expression of `concurrent_iff` as a sum of six sines. -/
theorem concurrency_expr (n i₁ j₁ i₂ j₂ i₃ j₃ : ℕ) :
    vertex n i₁ * vertex n j₁ * (vertex n i₂ + vertex n j₂ - vertex n i₃ - vertex n j₃) +
      vertex n i₂ * vertex n j₂ * (vertex n i₃ + vertex n j₃ - vertex n i₁ - vertex n j₁) +
      vertex n i₃ * vertex n j₃ * (vertex n i₁ + vertex n j₁ - vertex n i₂ - vertex n j₂) =
    2 * I * exp (((Real.pi * ((i₁ + j₁ + i₂ + j₂ + i₃ + j₃ : ℕ) : ℝ) / n : ℝ)) * I) *
      ∑ r, (Real.sin (Real.pi * (mVec i₁ j₁ i₂ j₂ i₃ j₃ r : ℝ) / n) : ℂ) := by
  set w := exp (Real.pi / n * I) with hw
  set S := i₁ + j₁ + i₂ + j₂ + i₃ + j₃ with hS
  simp only [vertex_eq_w_pow]
  have expand : w ^ (2 * i₁) * w ^ (2 * j₁) * (w ^ (2 * i₂) + w ^ (2 * j₂) - w ^ (2 * i₃) -
      w ^ (2 * j₃)) + w ^ (2 * i₂) * w ^ (2 * j₂) * (w ^ (2 * i₃) + w ^ (2 * j₃) - w ^ (2 * i₁) -
      w ^ (2 * j₁)) + w ^ (2 * i₃) * w ^ (2 * j₃) * (w ^ (2 * i₁) + w ^ (2 * j₁) - w ^ (2 * i₂) -
      w ^ (2 * j₂)) =
      (w ^ (2 * i₁ + 2 * i₃ + 2 * j₃) - w ^ (2 * j₁ + 2 * i₂ + 2 * j₂)) +
      (w ^ (2 * j₁ + 2 * i₃ + 2 * j₃) - w ^ (2 * i₁ + 2 * i₂ + 2 * j₂)) +
      (w ^ (2 * i₁ + 2 * j₁ + 2 * i₂) - w ^ (2 * j₂ + 2 * i₃ + 2 * j₃)) +
      (w ^ (2 * i₁ + 2 * j₁ + 2 * j₂) - w ^ (2 * i₂ + 2 * i₃ + 2 * j₃)) +
      (w ^ (2 * i₂ + 2 * j₂ + 2 * i₃) - w ^ (2 * i₁ + 2 * j₁ + 2 * j₃)) +
      (w ^ (2 * i₂ + 2 * j₂ + 2 * j₃) - w ^ (2 * i₁ + 2 * j₁ + 2 * i₃)) := by ring
  rw [expand, hw,
    pair_term n (2 * i₁ + 2 * i₃ + 2 * j₃) (2 * j₁ + 2 * i₂ + 2 * j₂) S
      (mVec i₁ j₁ i₂ j₂ i₃ j₃ 0) (by simp [mVec]; ring) (by omega),
    pair_term n (2 * j₁ + 2 * i₃ + 2 * j₃) (2 * i₁ + 2 * i₂ + 2 * j₂) S
      (mVec i₁ j₁ i₂ j₂ i₃ j₃ 1) (by simp [mVec]; ring) (by omega),
    pair_term n (2 * i₁ + 2 * j₁ + 2 * i₂) (2 * j₂ + 2 * i₃ + 2 * j₃) S
      (mVec i₁ j₁ i₂ j₂ i₃ j₃ 2) (by simp [mVec]; ring) (by omega),
    pair_term n (2 * i₁ + 2 * j₁ + 2 * j₂) (2 * i₂ + 2 * i₃ + 2 * j₃) S
      (mVec i₁ j₁ i₂ j₂ i₃ j₃ 3) (by simp [mVec]; ring) (by omega),
    pair_term n (2 * i₂ + 2 * j₂ + 2 * i₃) (2 * i₁ + 2 * j₁ + 2 * j₃) S
      (mVec i₁ j₁ i₂ j₂ i₃ j₃ 4) (by simp [mVec]; ring) (by omega),
    pair_term n (2 * i₂ + 2 * j₂ + 2 * j₃) (2 * i₁ + 2 * j₁ + 2 * i₃) S
      (mVec i₁ j₁ i₂ j₂ i₃ j₃ 5) (by simp [mVec]; ring) (by omega),
    Fin.sum_univ_six]
  ring

/-- **Three lines through one point and the sum of six sines.** For the lines through the vertices
`i₁, j₁`, `i₂, j₂`, `i₃, j₃` (each pair distinct, the first two lines not parallel), the three lines
have a common point if and only if `∑_r sin (π m_r / n) = 0`. -/
theorem concurrent_iff_sin {n i₁ j₁ i₂ j₂ i₃ j₃ : ℕ} (h₁ : vertex n i₁ ≠ vertex n j₁)
    (h₂ : vertex n i₂ ≠ vertex n j₂) (h₃ : vertex n i₃ ≠ vertex n j₃)
    (hpar : vertex n i₁ * vertex n j₁ ≠ vertex n i₂ * vertex n j₂) :
    (∃ z, z ∈ lineThrough (vertex n i₁) (vertex n j₁) ∧ z ∈ lineThrough (vertex n i₂) (vertex n j₂) ∧
        z ∈ lineThrough (vertex n i₃) (vertex n j₃)) ↔
      ∑ r, Real.sin (Real.pi * (mVec i₁ j₁ i₂ j₂ i₃ j₃ r : ℝ) / n) = 0 := by
  have hv : ∀ k, ‖vertex n k‖ = 1 := fun k => by
    rw [vertex_eq_exp, Complex.norm_exp_ofReal_mul_I]
  rw [concurrent_iff (hv i₁) (hv j₁) (hv i₂) (hv j₂) (hv i₃) (hv j₃) h₁ h₂ h₃ hpar]
  have key := concurrency_expr n i₁ j₁ i₂ j₂ i₃ j₃
  have hE : 2 * I * exp (((Real.pi * ((i₁ + j₁ + i₂ + j₂ + i₃ + j₃ : ℕ) : ℝ) / n : ℝ)) * I) ≠ 0 :=
    mul_ne_zero (mul_ne_zero two_ne_zero I_ne_zero) (Complex.exp_ne_zero _)
  constructor
  · intro h
    have h0 : vertex n i₁ * vertex n j₁ * (vertex n i₂ + vertex n j₂ - vertex n i₃ - vertex n j₃) +
      vertex n i₂ * vertex n j₂ * (vertex n i₃ + vertex n j₃ - vertex n i₁ - vertex n j₁) +
      vertex n i₃ * vertex n j₃ * (vertex n i₁ + vertex n j₁ - vertex n i₂ - vertex n j₂) = 0 := by
      linear_combination h
    rw [key] at h0
    have := (mul_eq_zero.mp h0).resolve_left hE
    exact_mod_cast this
  · intro h
    have h' : ∑ r, (Real.sin (Real.pi * (mVec i₁ j₁ i₂ j₂ i₃ j₃ r : ℝ) / n) : ℂ) = 0 := by
      exact_mod_cast h
    have h0 := key
    rw [h', mul_zero] at h0
    linear_combination h0

end PolygonLines
