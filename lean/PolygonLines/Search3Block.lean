import PolygonLines.Search3Child

/-!
# A consistent child exists: blocks

Codes of block positions (`code_spec`), updates of the boxes (`box_shrink`, `box_reset`), the value
of a later position of an opened block (`block_rel`, `blockC_cast`), and the child of a state for a
slot of an opened block (`child_block`).
-/

namespace PolygonLines.S3

open PolygonLines

lemma code_spec {c b s : ℕ} (hc : c < V) (hb : b < 4) (hs : s < 2) :
    (2 + 4 * (c + V * (b + 4 * s))) % 4 = 2 ∧ pc (2 + 4 * (c + V * (b + 4 * s))) = c ∧
      pb (2 + 4 * (c + V * (b + 4 * s))) = b ∧ ps (2 + 4 * (c + V * (b + 4 * s))) = s ∧
      2 + 4 * (c + V * (b + 4 * s)) < W := by
  simp only [pc, pb, ps, ndiv, nmod]
  unfold V W at *
  refine ⟨by omega, by omega, by omega, by omega, by omega⟩

lemma two_digits_le (N i : ℕ) : digit V N i * V ^ i + digit V N (i + 1) * V ^ (i + 1) ≤ N := by
  have hV := V_pos
  have e1 := Nat.div_add_mod (N / V ^ i) V
  have e2 : N / V ^ i / V = N / V ^ (i + 1) := by rw [Nat.div_div_eq_div_mul, pow_succ]
  have e3 : digit V N (i + 1) ≤ N / V ^ (i + 1) := Nat.mod_le _ _
  have e4 : digit V N i + V * digit V N (i + 1) ≤ N / V ^ i := by
    unfold digit at *; rw [e2] at e1; nlinarith
  calc digit V N i * V ^ i + digit V N (i + 1) * V ^ (i + 1)
      = (digit V N i + V * digit V N (i + 1)) * V ^ i := by ring
    _ ≤ N / V ^ i * V ^ i := Nat.mul_le_mul_right _ e4
    _ ≤ N := Nat.div_mul_le_self _ _

/-- The box of block `b` shrinks to `(l, h)`. -/
lemma box_shrink {B b l h : ℕ} (hl : blo B b ≤ l) (hlh : l < h) (hh : h ≤ bhi B b) :
    blo (B + (l - blo B b) * V ^ (2 * b) - (bhi B b - h) * V ^ (2 * b + 1)) b = l ∧
    bhi (B + (l - blo B b) * V ^ (2 * b) - (bhi B b - h) * V ^ (2 * b + 1)) b = h ∧
    ∀ b', b' ≠ b →
      blo (B + (l - blo B b) * V ^ (2 * b) - (bhi B b - h) * V ^ (2 * b + 1)) b' = blo B b' ∧
      bhi (B + (l - blo B b) * V ^ (2 * b) - (bhi B b - h) * V ^ (2 * b + 1)) b' = bhi B b' := by
  have hh0 := bhi_lt B b
  have hroom : digit V B (2 * b) + (l - blo B b) < V := by rw [← blo_eq_digit]; omega
  have d1 : digit V (B + (l - blo B b) * V ^ (2 * b)) (2 * b) = l := by
    rw [digit_add_self V_pos hroom, ← blo_eq_digit]; omega
  have d2 : ∀ i, i ≠ 2 * b → digit V (B + (l - blo B b) * V ^ (2 * b)) i = digit V B i :=
    fun i hi => digit_add_ne V_pos hroom hi
  set B1 := B + (l - blo B b) * V ^ (2 * b) with hB1
  have dh : digit V B1 (2 * b + 1) = bhi B b := by rw [d2 _ (by omega), ← bhi_eq_digit]
  obtain ⟨hle, -, -⟩ := digit_clear (N := B1) (i := 2 * b + 1) V_pos
  rw [dh] at hle
  have key : B1 - (bhi B b - h) * V ^ (2 * b + 1) =
      B1 - digit V B1 (2 * b + 1) * V ^ (2 * b + 1) + h * V ^ (2 * b + 1) := by
    rw [dh, Nat.sub_mul]
    have : h * V ^ (2 * b + 1) ≤ bhi B b * V ^ (2 * b + 1) := Nat.mul_le_mul_right _ hh
    omega
  obtain ⟨r1, r2⟩ := digit_replace (N := B1) (i := 2 * b + 1) (d' := h) V_pos (by omega)
  rw [key]
  refine ⟨?_, ?_, fun b' hb' => ?_⟩
  · rw [blo_eq_digit, r2 _ (by omega), d1]
  · rw [bhi_eq_digit, r1]
  · rw [blo_eq_digit, bhi_eq_digit, r2 _ (by omega), r2 _ (by omega), d2 _ (by omega),
      d2 _ (by omega), ← blo_eq_digit, ← bhi_eq_digit]
    exact ⟨rfl, rfl⟩

/-- The box of block `b` is set to `(x, y)`. -/
lemma box_reset {B b x y : ℕ} (hx : x < V) (hy : y < V) :
    blo (B - (blo B b * V ^ (2 * b) + bhi B b * V ^ (2 * b + 1)) + x * V ^ (2 * b) +
      y * V ^ (2 * b + 1)) b = x ∧
    bhi (B - (blo B b * V ^ (2 * b) + bhi B b * V ^ (2 * b + 1)) + x * V ^ (2 * b) +
      y * V ^ (2 * b + 1)) b = y ∧
    ∀ b', b' ≠ b →
      blo (B - (blo B b * V ^ (2 * b) + bhi B b * V ^ (2 * b + 1)) + x * V ^ (2 * b) +
        y * V ^ (2 * b + 1)) b' = blo B b' ∧
      bhi (B - (blo B b * V ^ (2 * b) + bhi B b * V ^ (2 * b + 1)) + x * V ^ (2 * b) +
        y * V ^ (2 * b + 1)) b' = bhi B b' := by
  obtain ⟨r1, r2⟩ := digit_replace (N := B) (i := 2 * b) (d' := x) V_pos hx
  set B1 := B - digit V B (2 * b) * V ^ (2 * b) + x * V ^ (2 * b) with hB1
  obtain ⟨s1, s2⟩ := digit_replace (N := B1) (i := 2 * b + 1) (d' := y) V_pos hy
  have hd1 : digit V B1 (2 * b + 1) = bhi B b := by rw [r2 _ (by omega), ← bhi_eq_digit]
  have htwo := two_digits_le B (2 * b)
  rw [← blo_eq_digit, show 2 * b + 1 = 2 * b + 1 from rfl, ← bhi_eq_digit] at htwo
  have hle1 : digit V B1 (2 * b + 1) * V ^ (2 * b + 1) ≤ B1 := (digit_clear V_pos).1
  rw [hd1] at hle1
  have key : B - (blo B b * V ^ (2 * b) + bhi B b * V ^ (2 * b + 1)) + x * V ^ (2 * b) +
      y * V ^ (2 * b + 1) = B1 - digit V B1 (2 * b + 1) * V ^ (2 * b + 1) + y * V ^ (2 * b + 1) := by
    rw [hd1, hB1, ← blo_eq_digit]
    rw [hB1, ← blo_eq_digit] at hle1
    omega
  rw [key]
  refine ⟨?_, ?_, fun b' hb' => ?_⟩
  · rw [blo_eq_digit, s2 _ (by omega), r1]
  · rw [bhi_eq_digit, s1]
  · rw [blo_eq_digit, bhi_eq_digit, s2 _ (by omega), s2 _ (by omega), r2 _ (by omega),
      r2 _ (by omega), ← blo_eq_digit, ← bhi_eq_digit]
    exact ⟨rfl, rfl⟩

/-! ### The value of a later position of an opened block -/

/-- The sign of `s₀ s₁`. -/
def sx (s0 s1 : ℕ) : ℕ := if s0 = s1 then 0 else 1

lemma sgn_mul {s0 s1 : ℕ} (h0 : s0 < 2) (h1 : s1 < 2) : sgn s0 * sgn s1 = sgn (sx s0 s1) := by
  interval_cases s0 <;> interval_cases s1 <;> simp [sgn, sx]

lemma block_rel {xr t yb : ℝ} {e e0 s1 s0 : ℕ} {m m0 : ℤ} (hs1 : s1 < 2) (hs0 : s0 < 2)
    (h1 : xr / 4620 - 1 / 2 = sgn s1 * (yb + 2 * e / 2310) + 2 * m)
    (h0 : t / 4620 - 1 / 2 = sgn s0 * (yb + 2 * e0 / 2310) + 2 * m0) :
    ∃ M : ℤ, xr = 2310 - 2310 * sgn (sx s0 s1) + 4 * sgn s1 * ((e : ℝ) - e0) + 9240 * M +
      sgn (sx s0 s1) * t := by
  interval_cases s0 <;> interval_cases s1 <;> simp only [sgn, sx] at h0 h1 ⊢ <;> norm_num at h0 h1 ⊢
  · exact ⟨m - m0, by push_cast; linarith⟩
  · exact ⟨m + m0, by push_cast; linarith⟩
  · exact ⟨m + m0, by push_cast; linarith⟩
  · exact ⟨m - m0, by push_cast; linarith⟩

lemma blockC_cast {e e0 s1 s m : ℕ} (he : e ≤ 1848) (he0 : e0 ≤ 1848) :
    (blockC e e0 s1 s m : ℝ) = (if s = 1 then 104620 else 100000) + 9240 * m +
      4 * (if s1 = 1 then (e0 : ℝ) else e) - 4 * (if s1 = 1 then (e : ℝ) else e0) - 27720 := by
  unfold blockC
  simp only [nbeq, nadd, nsub, nmul, cond_eq_ite, OFF]
  split_ifs <;>
  · rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; push_cast; ring

/-! ### Membership in the children -/

lemma mem_children_block {J : List ℕ} {st : St} {r b : ℕ} {st' : St} (hb : b < st.rb.length)
    (ho : st.opn.getD b 0 ≠ 0)
    (h : st' ∈ kidsBlock st r b ((st.opn.getD b 0 - 1) / 2) ((st.opn.getD b 0 - 1) % 2)) :
    st' ∈ children J st r := by
  unfold children
  rw [List.mem_append, flatMapN_eq, List.mem_flatMap]
  refine Or.inr ⟨b, by rw [range'_eq]; exact List.mem_range.mpr hb, ?_⟩
  simp only [getN_eq, nbeq, nsub, ndiv, nmod, cond_eq_ite, if_neg ho]
  exact h

lemma mem_children_open {J : List ℕ} {st : St} {r b : ℕ} {st' : St} (hb : b < st.rb.length)
    (ho : st.opn.getD b 0 = 0) (h : st' ∈ kidsOpen J st r b) : st' ∈ children J st r := by
  unfold children
  rw [List.mem_append, flatMapN_eq, List.mem_flatMap]
  refine Or.inr ⟨b, by rw [range'_eq]; exact List.mem_range.mpr hb, ?_⟩
  simp only [getN_eq, nbeq, cond_eq_ite, if_pos ho]
  exact h

end PolygonLines.S3
