import PolygonLines.Search3Bounds

/-!
# The Farkas certificates

At a leaf `P` every position is `X_r = c_r + s_r T_{b_r}`. A certificate accepted by `farkas`
shows that no such `X` lies on the open simplex (`farkas_sound`): the combination
`∑ λ_i f_i(X) + μ ∑ X_r` of the six forms and the sum has no `T` terms and equals the constant `K`;
it is positive if some `λ_i > 0` (the forms are positive) and `0` if all `λ_i = 0`.
-/

namespace PolygonLines.S3

/-- `s_r` on block `b`. -/
def sb (P r b : ℕ) : ℤ := if leafB P r = b then leafS P r else 0

lemma leafS_mul {P r : ℕ} (hB : leafS P r ≠ 0 → leafB P r < 3) (T : ℕ → ℝ) :
    (leafS P r : ℝ) * T (leafB P r) = (sb P r 0 : ℝ) * T 0 + (sb P r 1 : ℝ) * T 1 + (sb P r 2 : ℝ) * T 2 := by
  unfold sb
  by_cases h : leafS P r = 0
  · simp [h]
  · have := hB h
    interval_cases hb : leafB P r <;> simp

theorem farkas_sound {P : ℕ} {cert : List ℕ} (h : farkas P cert = true) {X T : ℕ → ℝ}
    (hX : InSimp X) (hB : ∀ r < 6, leafS P r ≠ 0 → leafB P r < 3)
    (hP : ∀ r < 6, X r = leafC P r + leafS P r * T (leafB P r)) : False := by
  have hlen : cert.length = 8 := by
    simp only [farkas, Bool.and_eq_true, beq_iff_eq] at h
    exact h.1.1.1.1
  rcases cert with _|⟨l0,_|⟨l1,_|⟨l2,_|⟨l3,_|⟨l4,_|⟨l5,_|⟨mp,_|⟨mn,_|⟨a8,t⟩⟩⟩⟩⟩⟩⟩⟩⟩ <;>
    simp only [List.length_cons, List.length_nil] at hlen <;> try omega
  have e : ∀ r < 6, X r = leafC P r + (sb P r 0 : ℝ) * T 0 + (sb P r 1 : ℝ) * T 1 +
      (sb P r 2 : ℝ) * T 2 := by
    intro r hr
    rw [hP r hr, leafS_mul (hB r hr)]; ring
  obtain ⟨f1, f2, f3, f4, f5, f6, f7⟩ := hX
  simp only [farkas, dotL, fcoef, fconst, List.take, List.map, List.getD_cons_succ,
    List.getD_cons_zero, List.foldl, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq,
    Bool.or_eq_true, List.length_cons, List.length_nil] at h
  obtain ⟨⟨⟨⟨-, h0⟩, h1⟩, h2⟩, hK⟩ := h
  simp only [sb] at e
  push_cast at e
  simp only [nbeq, cond_eq_ite, Int.ofNat_eq_natCast] at h0 h1 h2 hK
  have c0 := congrArg (fun z : ℤ => (z : ℝ) * T 0) h0
  have c1 := congrArg (fun z : ℤ => (z : ℝ) * T 1) h1
  have c2 := congrArg (fun z : ℤ => (z : ℝ) * T 2) h2
  simp only [Int.cast_zero, zero_mul] at c0 c1 c2
  push_cast at c0 c1 c2
  have m7 : ((mp : ℝ) - mn) * (X 0 + X 1 + X 2 + X 3 + X 4 + X 5) = 0 := by rw [f7]; ring
  have p1 : (0 : ℝ) ≤ l0 * (-2 * X 0 - 2 * X 3) := mul_nonneg (Nat.cast_nonneg _) f1.le
  have p2 : (0 : ℝ) ≤ l1 * (2 * X 1 + 2 * X 2) := mul_nonneg (Nat.cast_nonneg _) f2.le
  have p3 : (0 : ℝ) ≤ l2 * (-2 * X 4 + 2 * X 5) := mul_nonneg (Nat.cast_nonneg _) f3.le
  have p4 : (0 : ℝ) ≤ l3 * (X 0 + X 1 - X 2 + X 3 + X 4 - X 5) := mul_nonneg (Nat.cast_nonneg _) f4.le
  have p5 : (0 : ℝ) ≤ l4 * (-X 0 - X 1 - X 2 + X 3 + X 4 - X 5) := mul_nonneg (Nat.cast_nonneg _) f5.le
  have p6 : (0 : ℝ) ≤ l5 * (18480 + 2 * X 0 - 2 * X 1) := mul_nonneg (Nat.cast_nonneg _) f6.le
  rcases hK with ⟨hs, hK⟩ | ⟨hs, hK⟩
  · have hpos : (0 : ℝ) < l0 * (-2 * X 0 - 2 * X 3) + l1 * (2 * X 1 + 2 * X 2) +
        l2 * (-2 * X 4 + 2 * X 5) + l3 * (X 0 + X 1 - X 2 + X 3 + X 4 - X 5) +
        l4 * (-X 0 - X 1 - X 2 + X 3 + X 4 - X 5) + l5 * (18480 + 2 * X 0 - 2 * X 1) := by
      have : 0 < l0 ∨ 0 < l1 ∨ 0 < l2 ∨ 0 < l3 ∨ 0 < l4 ∨ 0 < l5 := by omega
      rcases this with h | h | h | h | h | h
      · have := mul_pos (Nat.cast_pos.mpr h : (0 : ℝ) < l0) f1; linarith
      · have := mul_pos (Nat.cast_pos.mpr h : (0 : ℝ) < l1) f2; linarith
      · have := mul_pos (Nat.cast_pos.mpr h : (0 : ℝ) < l2) f3; linarith
      · have := mul_pos (Nat.cast_pos.mpr h : (0 : ℝ) < l3) f4; linarith
      · have := mul_pos (Nat.cast_pos.mpr h : (0 : ℝ) < l4) f5; linarith
      · have := mul_pos (Nat.cast_pos.mpr h : (0 : ℝ) < l5) f6; linarith
    have hK' := (Int.cast_le (R := ℝ)).mpr hK
    push_cast at hK'
    rw [e 0 (by norm_num), e 1 (by norm_num), e 2 (by norm_num), e 3 (by norm_num),
      e 4 (by norm_num), e 5 (by norm_num)] at hpos m7
    linarith
  · have hz : l0 = 0 ∧ l1 = 0 ∧ l2 = 0 ∧ l3 = 0 ∧ l4 = 0 ∧ l5 = 0 := by omega
    obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := hz
    apply hK
    apply Int.cast_injective (α := ℝ)
    push_cast
    rw [e 0 (by norm_num), e 1 (by norm_num), e 2 (by norm_num), e 3 (by norm_num),
      e 4 (by norm_num), e 5 (by norm_num)] at m7
    push_cast at c0 c1 c2
    linarith

end PolygonLines.S3
