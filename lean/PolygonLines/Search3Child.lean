import PolygonLines.Search3Inv

/-!
# A consistent child exists: positions and constants

Writing a code into an unassigned position (`pos_add_self`, `pos_add_ne`), and the child of a state
for a remaining constant (`child_const`).
-/

namespace PolygonLines.S3

open PolygonLines

lemma W_pos : 0 < W := by unfold W; norm_num

lemma pos_add_self {P r v : ℕ} (h0 : pos P r = 0) (hv : v < W) : pos (P + v * W ^ r) r = v := by
  rw [pos_eq_digit] at h0 ⊢
  rw [digit_add_self W_pos (by rw [h0]; omega), h0, zero_add]

lemma pos_add_ne {P r r' v : ℕ} (h0 : pos P r = 0) (hv : v < W) (hr : r' ≠ r) :
    pos (P + v * W ^ r) r' = pos P r' := by
  rw [pos_eq_digit] at h0 ⊢
  rw [digit_add_ne W_pos (by rw [h0]; omega) hr, ← pos_eq_digit]

lemma LOe_ge (r : ℕ) : 90760 ≤ LOe r := by
  unfold LOe; simp only [nbeq, cond_eq_ite]; split_ifs <;> norm_num

lemma HIe_le' (r : ℕ) : HIe r ≤ 109240 := by
  unfold HIe; simp only [nbeq, cond_eq_ite]; split_ifs <;> norm_num

lemma mem_candK {r k x : ℕ} (hk : k ≤ 2310) (hr : LOe r < x ∧ x < HIe r)
    (hx : x + 18480 = 102310 + 2 * k ∨ x + 9240 = 102310 + 2 * k ∨ x = 102310 + 2 * k ∨
      x = 102310 + 2 * k + 9240 ∨ x = 102310 + 2 * k + 18480 ∨
      x + 18480 + 2 * k = 102310 ∨ x + 9240 + 2 * k = 102310 ∨ x + 2 * k = 102310 ∨
      x + 2 * k = 102310 + 9240 ∨ x + 2 * k = 102310 + 18480) : x ∈ candK r k := by
  have mem_c : ∀ z, x ∈ (if LOe r < z ∧ z < HIe r then [z] else []) ↔ (LOe r < z ∧ z < HIe r) ∧ x = z := by
    intro z; split_ifs with h <;> simp [h]
  unfold candK
  simp only [nadd, nsub, nmul, nblt]
  rw [mem_dedupN]
  simp only [← Bool.decide_and, cond_eq_ite, List.mem_append, mem_c]
  rcases hx with h | h | h | h | h | h | h | h | h | h
  · simp only [show 102310 + 2 * k - 18480 = x by omega, hr, and_self, or_true, true_or]
  · simp only [show 102310 + 2 * k - 9240 = x by omega, hr, and_self, or_true, true_or]
  · simp only [show 102310 + 2 * k = x by omega, hr, and_self, or_true, true_or]
  · simp only [show 102310 + 2 * k + 9240 = x by omega, hr, and_self, or_true, true_or]
  · simp only [show 102310 + 2 * k + 18480 = x by omega, hr, and_self, or_true, true_or]
  · simp only [show 102310 - 2 * k - 18480 = x by omega, hr, and_self, or_true, true_or]
  · simp only [show 102310 - 2 * k - 9240 = x by omega, hr, and_self, or_true, true_or]
  · simp only [show 102310 - 2 * k = x by omega, hr, and_self, or_true, true_or]
  · simp only [show 102310 - 2 * k + 9240 = x by omega, hr, and_self, or_true, true_or]
  · simp only [show 102310 - 2 * k + 18480 = x by omega, hr, and_self, or_true, true_or]

lemma mem_kidsK {st : St} {r k x N : ℕ} (hk : k ∈ st.remC) (hx : x ∈ candK r k)
    (ht : tighten (st.P + (1 + 4 * x) * W ^ r) st.B (omask st.opn) = N + 1) :
    (⟨st.P + (1 + 4 * x) * W ^ r, N, st.remC.erase k, st.rb, st.opn⟩ : St) ∈ kidsK st r := by
  unfold kidsK
  rw [flatMapN_eq, List.mem_flatMap]
  refine ⟨k, mem_dedupN.mpr hk, ?_⟩
  rw [filterMapN_eq, List.mem_filterMap]
  refine ⟨x, hx, ?_⟩
  simp only [nadd, nmul, npow, nsub, nbeq, cond_eq_ite, ht, eraseN_eq, Nat.add_sub_cancel]
  simp

/-- The real value of a constant position. -/
lemma const_val {X : ℕ → ℝ} {r k : ℕ} (hv : kval k = val X r) :
    ∃ s < 2, ∃ m : ℤ, X r + 100000 = 102310 + sgn s * (2 * k) + 9240 * m := by
  unfold kval val at hv
  rw [show Real.pi * k / 2310 = Real.pi * ((k : ℝ) / 2310) by ring] at hv
  obtain ⟨s, hs, m, hm⟩ := cos_eq_cos_pi hv
  refine ⟨s, hs, m, ?_⟩
  have : X r = 4620 * (sgn s * ((k : ℝ) / 2310) + 2 * m) + 2310 := by
    rw [← hm]; ring
  rw [this]; ring

theorem exists_cand {X : ℕ → ℝ} (hX : InSimp X) {r k : ℕ} (hr : r < 6) (hk : k ≤ 2310)
    (hv : kval k = val X r) : ∃ x : ℕ, (x : ℝ) = X r + 100000 ∧ x ∈ candK r k := by
  obtain ⟨s, hs, m, hm⟩ := const_val hv
  obtain ⟨hlo, hhi⟩ := range_of hX hr
  have l1 : (90760 : ℝ) ≤ LOe r := by exact_mod_cast LOe_ge r
  have l2 : (HIe r : ℝ) ≤ 109240 := by exact_mod_cast HIe_le' r
  have hk' : (k : ℝ) ≤ 2310 := by exact_mod_cast hk
  have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg _
  interval_cases s
  · simp only [sgn, if_true, one_mul] at hm
    have m1 : (-2 : ℝ) < m := by linarith
    have m2 : (m : ℝ) < 1 := by linarith
    have m1' : -2 < m := by exact_mod_cast m1
    have m2' : m < 1 := by exact_mod_cast m2
    interval_cases m
    all_goals push_cast at hm
    · refine ⟨102310 + 2 * k - 9240, ?_, ?_⟩
      · rw [Nat.cast_sub (by omega)]; push_cast; linarith
      · apply mem_candK hk _ (Or.inr (Or.inl (by omega)))
        constructor
        · rw [← Nat.cast_lt (α := ℝ), Nat.cast_sub (by omega)]; push_cast; linarith
        · rw [← Nat.cast_lt (α := ℝ), Nat.cast_sub (by omega)]; push_cast; linarith
    · refine ⟨102310 + 2 * k, ?_, ?_⟩
      · push_cast; linarith
      · apply mem_candK hk _ (Or.inr (Or.inr (Or.inl rfl)))
        constructor
        · rw [← Nat.cast_lt (α := ℝ)]; push_cast; linarith
        · rw [← Nat.cast_lt (α := ℝ)]; push_cast; linarith
  · simp only [sgn, one_ne_zero, if_false, neg_one_mul] at hm
    have m1 : (-2 : ℝ) < m := by linarith
    have m2 : (m : ℝ) < 2 := by linarith
    have m1' : -2 < m := by exact_mod_cast m1
    have m2' : m < 2 := by exact_mod_cast m2
    interval_cases m
    all_goals push_cast at hm
    · refine ⟨102310 - 2 * k - 9240, ?_, ?_⟩
      · rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; push_cast; linarith
      · apply mem_candK hk _ (by omega)
        constructor
        · rw [← Nat.cast_lt (α := ℝ), Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
          push_cast; linarith
        · rw [← Nat.cast_lt (α := ℝ), Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
          push_cast; linarith
    · refine ⟨102310 - 2 * k, ?_, ?_⟩
      · rw [Nat.cast_sub (by omega)]; push_cast; linarith
      · apply mem_candK hk _ (by omega)
        constructor
        · rw [← Nat.cast_lt (α := ℝ), Nat.cast_sub (by omega)]; push_cast; linarith
        · rw [← Nat.cast_lt (α := ℝ), Nat.cast_sub (by omega)]; push_cast; linarith
    · refine ⟨102310 - 2 * k + 9240, ?_, ?_⟩
      · rw [Nat.cast_add, Nat.cast_sub (by omega)]; push_cast; linarith
      · apply mem_candK hk _ (by omega)
        constructor
        · rw [← Nat.cast_lt (α := ℝ), Nat.cast_add, Nat.cast_sub (by omega)]; push_cast; linarith
        · rw [← Nat.cast_lt (α := ℝ), Nat.cast_add, Nat.cast_sub (by omega)]; push_cast; linarith

/-! ### The child for a constant -/

theorem child_const {J : List ℕ} {X T y : ℕ → ℝ} {r : ℕ} {rs : List ℕ} {st : St} (hX : InSimp X)
    (hI : Inv J X T y (r :: rs) st) {k : ℕ} (hk : k ∈ st.remC) (hv : kval k = val X r) :
    ∃ st' ∈ kidsK st r, Inv J X T y rs st' := by
  have hr6 : r < 6 := hI.lt6 r List.mem_cons_self
  have hp0 : pos st.P r = 0 := (hI.rem r hr6).mp List.mem_cons_self
  obtain ⟨x, hxr, hxc⟩ := exists_cand hX hr6 (hI.consts k hk) hv
  have hxW : 1 + 4 * x < W := by
    have h1 := (range_of hX hr6).2
    have h2 : (HIe r : ℝ) ≤ 109240 := by exact_mod_cast HIe_le' r
    have : (x : ℝ) < 109240 := by linarith
    have : x < 109240 := by exact_mod_cast this
    unfold W; omega
  have hpr : pos (st.P + (1 + 4 * x) * W ^ r) r = 1 + 4 * x := pos_add_self hp0 hxW
  have hpo : ∀ r', r' ≠ r → pos (st.P + (1 + 4 * x) * W ^ r) r' = pos st.P r' :=
    fun r' h => pos_add_ne hp0 hxW h
  have hS : SemB X T (st.P + (1 + 4 * x) * W ^ r) st.B (omask st.opn) := by
    obtain ⟨⟨h1, h2⟩, h3⟩ := hI.sem
    refine ⟨⟨fun r' hr' => ?_, fun r' hr' h => ?_⟩, h3⟩
    · by_cases e : r' = r
      · subst e; rw [hpr]; right; left
        refine ⟨by omega, ?_⟩
        rw [show (1 + 4 * x) / 4 = x by omega, hxr]; ring
      · rw [hpo r' e]; exact h1 r' hr'
    · by_cases e : r' = r
      · subst e; rw [hpr] at h; omega
      · rw [hpo r' e] at h ⊢; exact h2 r' hr' h
  obtain ⟨N, hN, hSN⟩ := tighten_sound hX hS
  refine ⟨_, mem_kidsK hk hxc hN, ?_⟩
  have hnd := hI.nodup
  rw [List.nodup_cons] at hnd
  have hkm : k ∈ (st.remC : Multiset ℕ) := by simpa using hk
  refine ⟨hSN, hnd.2, fun r' h => hI.lt6 r' (List.mem_cons_of_mem _ h), fun r' hr' => ?_, ?_,
    hI.lenb, hI.leno, hI.len3, fun r' hr' h => ?_, hI.full, hI.opnd, hI.slots,
    fun k' hk' => hI.consts k' (List.mem_of_mem_erase hk')⟩
  · by_cases e : r' = r
    · subst e
      simp only [hpr]
      constructor
      · intro h; exact absurd h hnd.1
      · intro h; omega
    · simp only [hpo r' e]
      rw [← hI.rem r' hr', List.mem_cons]
      simp [e]
  · have hv0 := hI.vals
    unfold mset at hv0 ⊢
    simp only [List.map_cons, ← Multiset.cons_coe] at hv0
    have := congrArg (fun M => Multiset.erase M (val X r)) hv0
    simp only [Multiset.erase_cons_head] at this
    simp only
    rw [this, ← hv, Multiset.erase_add_left_pos _ (Multiset.mem_map_of_mem _ hkm),
      map_erase_of_mem _ hkm, Multiset.coe_erase]
  · by_cases e : r' = r
    · subst e; simp only [hpr] at h; omega
    · simp only [hpo r' e] at h ⊢; exact hI.blk r' hr' h

end PolygonLines.S3
