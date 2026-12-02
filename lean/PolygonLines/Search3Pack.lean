import PolygonLines.Search3Bounds

/-!
# Soundness of the tightening of the boxes

The four sums of a form (`Lp`, `Ln`, `α`, `β`) are packed in one number in base `Z = 2^40`
(`pk`). If the parameter `T_b` of an opened block lies in its box, and the bounds of the other
positions hold, the inequality `Lp + α T' > Ln + β T'` (`T' = T_b + OFF`) holds, and `tight1` keeps
a box that contains `T'` (`tight1_sound`).
-/

namespace PolygonLines.S3

/-- Four numbers packed in base `Z`. -/
def pk (a b c d : ℕ) : ℕ := a + b * Z + c * (Z * Z) + d * (Z * (Z * Z))

lemma pk_add (a b c d a' b' c' d' : ℕ) :
    pk a b c d + pk a' b' c' d' = pk (a + a') (b + b') (c + c') (d + d') := by
  unfold pk; ring

lemma Z_pos : 0 < Z := by unfold Z; norm_num

lemma pk_mod {a b c d : ℕ} (ha : a < Z) : pk a b c d % Z = a := by
  unfold pk
  rw [show a + b * Z + c * (Z * Z) + d * (Z * (Z * Z)) = a + Z * (b + c * Z + d * (Z * Z)) by ring,
    Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt ha]

lemma pk_div {a b c d : ℕ} (ha : a < Z) : pk a b c d / Z = b + c * Z + d * (Z * Z) := by
  unfold pk
  rw [show a + b * Z + c * (Z * Z) + d * (Z * (Z * Z)) = a + Z * (b + c * Z + d * (Z * Z)) by ring,
    Nat.add_mul_div_left _ _ Z_pos, Nat.div_eq_of_lt ha, zero_add]

lemma pk_decode {a b c d : ℕ} (ha : a < Z) (hb : b < Z) (hc : c < Z) :
    pk a b c d % Z = a ∧ pk a b c d / Z % Z = b ∧ pk a b c d / (Z * Z) % Z = c ∧
      pk a b c d / (Z * (Z * Z)) = d := by
  have hZ := Z_pos
  refine ⟨pk_mod ha, ?_, ?_, ?_⟩
  · rw [pk_div ha, show b + c * Z + d * (Z * Z) = b + Z * (c + d * Z) by ring,
      Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hb]
  · rw [← Nat.div_div_eq_div_mul, pk_div ha,
      show b + c * Z + d * (Z * Z) = b + Z * (c + d * Z) by ring, Nat.add_mul_div_left _ _ hZ,
      Nat.div_eq_of_lt hb, zero_add, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hc]
  · rw [← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul, pk_div ha,
      show b + c * Z + d * (Z * Z) = b + Z * (c + d * Z) by ring, Nat.add_mul_div_left _ _ hZ,
      Nat.div_eq_of_lt hb, zero_add, Nat.add_mul_div_right _ _ hZ, Nat.div_eq_of_lt hc, zero_add]

/-! ### The contributions of the positions -/

lemma kind_eq (P b r : ℕ) : kind P b r =
    if pos P r % 4 = 2 ∧ pb (pos P r) = b then (if ps (pos P r) = 0 then 1 else 2) else 0 := by
  unfold kind
  by_cases h1 : pos P r % 4 = 2 <;> by_cases h2 : pb (pos P r) = b <;>
    by_cases h3 : ps (pos P r) = 0 <;> simp [nbeq, nmod, h1, h2, h3]

lemma cp_eq (P B b r k : ℕ) : cp P B b r k =
    if kind P b r = 0 then pk (k * hi P B r) 0 0 0
    else if kind P b r = 1 then pk (k * pc (pos P r)) (k * 100000) k 0
    else pk (k * (pc (pos P r) + 100000)) 0 0 k := by
  simp only [cp, nbeq, nadd, nmul, cond_eq_ite, OFF]
  split_ifs <;> simp only [pk] <;> ring

lemma cn_eq (P B b r k : ℕ) : cn P B b r k =
    if kind P b r = 0 then pk 0 (k * lo P B r) 0 0
    else if kind P b r = 1 then pk (k * 100000) (k * pc (pos P r)) 0 k
    else pk 0 (k * (pc (pos P r) + 100000)) k 0 := by
  simp only [cn, nbeq, nadd, nmul, cond_eq_ite, OFF]
  split_ifs <;> simp only [pk] <;> ring

lemma LOe_le (r : ℕ) : LOe r ≤ 109240 := by
  unfold LOe; simp only [nbeq, cond_eq_ite]; split_ifs <;> norm_num

lemma HIe_le (r : ℕ) : HIe r ≤ 109240 := by
  unfold HIe; simp only [nbeq, cond_eq_ite]; split_ifs <;> norm_num

lemma lo_lt (P B r : ℕ) : lo P B r < 2 ^ 23 := by
  have := pos_lt P r; have := pc_lt (pos P r); have := LOe_le r
  have := bhi_lt B (pb (pos P r)); have := blo_lt B (pb (pos P r))
  rw [lo_eq]; unfold W V at *; split_ifs <;> omega

lemma hi_lt (P B r : ℕ) : hi P B r < 2 ^ 23 := by
  have := pos_lt P r; have := pc_lt (pos P r); have := HIe_le r
  have := bhi_lt B (pb (pos P r)); have := blo_lt B (pb (pos P r))
  rw [hi_eq]; unfold W V at *; split_ifs <;> omega

/-- A position with positive coefficient `k`: `k X' + c ≤ a + (d - e) t` for `t = T_b + OFF`. -/
lemma cp_spec {X T : ℕ → ℝ} {P B b r k : ℕ} (hk : k ≤ 2) (hp : PosSem X T (pos P r) r)
    (hbnd : X r + 100000 ≤ hi P B r) :
    ∃ a c d e : ℕ, cp P B b r k = pk a c d e ∧ a < 2 ^ 25 ∧ c < 2 ^ 25 ∧ d ≤ 2 ∧ e ≤ 2 ∧
      (k : ℝ) * (X r + 100000) + c ≤ a + d * (T b + 100000) - e * (T b + 100000) := by
  have hpc := pc_lt (pos P r); have hhi := hi_lt P B r
  unfold V at hpc
  rw [cp_eq, kind_eq]
  by_cases h : pos P r % 4 = 2 ∧ pb (pos P r) = b
  · obtain ⟨h2, hb⟩ := h
    rcases hp with h0 | ⟨h1, -⟩ | ⟨-, hx⟩
    · omega
    · omega
    rw [hb] at hx
    rw [if_pos (And.intro h2 hb)]
    by_cases hs : ps (pos P r) = 0
    · simp only [hs, ↓reduceIte]
      rw [if_pos hs] at hx
      refine ⟨k * pc (pos P r), k * 100000, k, 0, rfl, ?_, ?_, hk, by norm_num, ?_⟩
      · norm_num; nlinarith
      · norm_num; nlinarith
      · push_cast; rw [hx]; apply le_of_eq; ring
    · simp only [hs, ↓reduceIte]
      rw [if_neg hs] at hx
      refine ⟨k * (pc (pos P r) + 100000), 0, 0, k, rfl, ?_, by norm_num, by norm_num, hk, ?_⟩
      · norm_num; nlinarith
      · push_cast; rw [hx]; apply le_of_eq; ring
  · simp only [h, ↓reduceIte]
    refine ⟨k * hi P B r, 0, 0, 0, rfl, ?_, by norm_num, by norm_num, by norm_num, ?_⟩
    · norm_num; nlinarith
    · push_cast
      have : (0 : ℝ) ≤ k := Nat.cast_nonneg _
      nlinarith

/-- A position with negative coefficient `-k`: `c + (e - d) t ≤ k X' + a`. -/
lemma cn_spec {X T : ℕ → ℝ} {P B b r k : ℕ} (hk : k ≤ 2) (hp : PosSem X T (pos P r) r)
    (hbnd : (lo P B r : ℝ) ≤ X r + 100000) :
    ∃ a c d e : ℕ, cn P B b r k = pk a c d e ∧ a < 2 ^ 25 ∧ c < 2 ^ 25 ∧ d ≤ 2 ∧ e ≤ 2 ∧
      (c : ℝ) + e * (T b + 100000) - d * (T b + 100000) ≤ k * (X r + 100000) + a := by
  have hpc := pc_lt (pos P r); have hlo := lo_lt P B r
  unfold V at hpc
  rw [cn_eq, kind_eq]
  by_cases h : pos P r % 4 = 2 ∧ pb (pos P r) = b
  · obtain ⟨h2, hb⟩ := h
    rcases hp with h0 | ⟨h1, -⟩ | ⟨-, hx⟩
    · omega
    · omega
    rw [hb] at hx
    rw [if_pos (And.intro h2 hb)]
    by_cases hs : ps (pos P r) = 0
    · simp only [hs, ↓reduceIte]
      rw [if_pos hs] at hx
      refine ⟨k * 100000, k * pc (pos P r), 0, k, rfl, ?_, ?_, by norm_num, hk, ?_⟩
      · norm_num; nlinarith
      · norm_num; nlinarith
      · push_cast; rw [hx]; apply le_of_eq; ring
    · simp only [hs, ↓reduceIte]
      rw [if_neg hs] at hx
      refine ⟨0, k * (pc (pos P r) + 100000), k, 0, rfl, by norm_num, ?_, hk, by norm_num, ?_⟩
      · norm_num; nlinarith
      · push_cast; rw [hx]; apply le_of_eq; ring
  · simp only [h, ↓reduceIte]
    refine ⟨0, k * lo P B r, 0, 0, rfl, by norm_num, ?_, by norm_num, by norm_num, ?_⟩
    · norm_num; nlinarith
    · push_cast
      have : (0 : ℝ) ≤ k := Nat.cast_nonneg _
      nlinarith

end PolygonLines.S3
