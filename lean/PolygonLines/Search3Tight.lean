import PolygonLines.Search3Pack

/-!
# Soundness of `tighten`

If a search state is consistent with `X` on the open simplex and with the parameters `T` (`SemB`),
then `tighten` does not prune it, and the tightened boxes still contain the parameters
(`tighten_sound`).
-/

namespace PolygonLines.S3

/-- The positions are consistent with `X`, `T`, and the boxes of the blocks in use contain `T`. -/
def Sem (X T : ℕ → ℝ) (P B : ℕ) : Prop :=
  (∀ r < 6, PosSem X T (pos P r) r) ∧ (∀ r < 6, pos P r % 4 = 2 → BoxSem B T (pb (pos P r)))

/-- `Sem`, and the boxes of the opened blocks (bits of `ob`) contain `T`. -/
def SemB (X T : ℕ → ℝ) (P B ob : ℕ) : Prop :=
  Sem X T P B ∧ ∀ b < 3, ob / 2 ^ b % 2 = 1 → BoxSem B T b

lemma bnd_of_sem {X T : ℕ → ℝ} (hX : InSimp X) {P B : ℕ} (h : Sem X T P B) : Bnd X P B :=
  fun r hr => ⟨lo_le hX hr (h.1 r hr) (h.2 r hr), le_hi hX hr (h.1 r hr) (h.2 r hr)⟩

/-- The box of block `b` changes from `N` to `N'`, still contains `t`, and no other box changes. -/
def BoxUpd (N N' b : ℕ) (t : ℝ) : Prop :=
  ((blo N' b : ℕ) : ℝ) < t ∧ t < ((bhi N' b : ℕ) : ℝ) ∧
    ∀ b', b' ≠ b → blo N' b' = blo N b' ∧ bhi N' b' = bhi N b'

lemma boxUpd_refl {N b : ℕ} {t : ℝ} (h : ((blo N b : ℕ) : ℝ) < t ∧ t < ((bhi N b : ℕ) : ℝ)) :
    BoxUpd N N b t := ⟨h.1, h.2, fun _ _ => ⟨rfl, rfl⟩⟩

lemma V_pos : 0 < V := by unfold V; norm_num

lemma ceil_div {m d : ℕ} (hd : 0 < d) : m ≤ (m + d - 1) / d * d := by
  have h1 := Nat.div_add_mod (m + d - 1) d
  have h2 := Nat.mod_lt (m + d - 1) hd
  rw [Nat.mul_comm]
  set q := (m + d - 1) / d
  set ρ := (m + d - 1) % d
  have : d * q + ρ = m + d - 1 := h1
  omega

theorem tight1_sound {N b Q kp kn a c d e : ℕ} {t : ℝ}
    (hbox : ((blo N b : ℕ) : ℝ) < t ∧ t < ((bhi N b : ℕ) : ℝ))
    (hQ : Q = pk a c d e) (ha : a < Z) (hc : c < Z) (hd : d < Z)
    (hineq : ((c + kn : ℕ) : ℝ) + e * t < ((a + kp : ℕ) : ℝ) + d * t) :
    ∃ N', tight1 (N + 1) b Q kp kn = N' + 1 ∧ BoxUpd N N' b t := by
  obtain ⟨h1, h2, h3, h4⟩ := pk_decode (d := e) ha hc hd
  subst hQ
  have ht0 : (0 : ℝ) < t := lt_of_le_of_lt (Nat.cast_nonneg _) hbox.1
  set l := blo N b with hl
  set h := bhi N b with hh
  have hlV : l < V := blo_lt N b
  have hhV : h < V := bhi_lt N b
  have hlh : l < h := by exact_mod_cast hbox.1.trans hbox.2
  simp only [tight1, nbeq, nblt, nble, nadd, nsub, nmul, ndiv, nmod, npow, cond_eq_ite,
    Nat.add_sub_cancel, h1, h2, h3, h4, ← hl, ← hh]
  rw [if_neg (Nat.succ_ne_zero N)]
  push_cast at hineq
  by_cases hde : d = e
  · subst hde
    have : c + kn < a + kp := by
      have : ((c + kn : ℕ) : ℝ) < (a + kp : ℕ) := by push_cast; linarith
      exact_mod_cast this
    rw [if_pos rfl, if_pos this]
    exact ⟨N, rfl, boxUpd_refl hbox⟩
  rw [if_neg hde]
  by_cases hed : e < d
  · rw [if_pos hed]
    by_cases hLL : a + kp ≤ c + kn
    · rw [if_pos hLL]
      set q := (c + kn - (a + kp)) / (d - e) with hq
      have hde' : 0 < d - e := by omega
      have hq1 : q * (d - e) ≤ c + kn - (a + kp) := Nat.div_mul_le_self _ _
      have hqt : (q : ℝ) < t := by
        have e1 : ((q * (d - e) : ℕ) : ℝ) ≤ ((c + kn - (a + kp) : ℕ) : ℝ) := by exact_mod_cast hq1
        rw [Nat.cast_mul, Nat.cast_sub hed.le, Nat.cast_sub hLL] at e1
        push_cast at e1
        have hpos : (0 : ℝ) < (d : ℝ) - e := by
          have : (e : ℝ) < d := by exact_mod_cast hed
          linarith
        by_contra hcon
        push Not at hcon
        nlinarith
      have hmax : ((max l q : ℕ) : ℝ) < t := by
        rcases le_total l q with hlq | hlq
        · rw [max_eq_right hlq]; exact hqt
        · rw [max_eq_left hlq]; exact hbox.1
      have hmh : max l q < h := by exact_mod_cast hmax.trans hbox.2
      rw [if_pos hmh]
      refine ⟨N + (max l q - l) * V ^ (2 * b), by ring, ?_⟩
      have hroom : digit V N (2 * b) + (max l q - l) < V := by
        rw [← blo_eq_digit, ← hl]; omega
      refine ⟨?_, ?_, fun b' hb' => ?_⟩
      · rw [blo_eq_digit, digit_add_self V_pos hroom, ← blo_eq_digit, ← hl,
          Nat.add_sub_cancel' (le_max_left _ _)]
        exact hmax
      · rw [bhi_eq_digit, digit_add_ne V_pos hroom (by omega), ← bhi_eq_digit, ← hh]
        exact hbox.2
      · rw [blo_eq_digit, bhi_eq_digit, digit_add_ne V_pos hroom (by omega),
          digit_add_ne V_pos hroom (by omega), ← blo_eq_digit, ← bhi_eq_digit]
        exact ⟨rfl, rfl⟩
    · rw [if_neg hLL]
      exact ⟨N, rfl, boxUpd_refl hbox⟩
  · rw [if_neg hed]
    have hde' : 0 < e - d := by omega
    by_cases hLL : c + kn < a + kp
    · rw [if_pos hLL]
      set m := a + kp - (c + kn) with hm
      set q := (m + (e - d) - 1) / (e - d) with hq
      have hq1 : m ≤ q * (e - d) := ceil_div hde'
      have hqt : t < (q : ℝ) := by
        have e1 : ((m : ℕ) : ℝ) ≤ ((q * (e - d) : ℕ) : ℝ) := by exact_mod_cast hq1
        rw [Nat.cast_mul, Nat.cast_sub (by omega : d ≤ e), hm, Nat.cast_sub hLL.le] at e1
        push_cast at e1
        have hpos : (0 : ℝ) < (e : ℝ) - d := by
          have : (d : ℝ) < e := by exact_mod_cast (show d < e by omega)
          linarith
        by_contra hcon
        push Not at hcon
        nlinarith
      have hmin : t < ((min h q : ℕ) : ℝ) := by
        rcases le_total h q with hhq | hhq
        · rw [min_eq_left hhq]; exact hbox.2
        · rw [min_eq_right hhq]; exact hqt
      have hlm : l < min h q := by exact_mod_cast hbox.1.trans hmin
      rw [if_pos hlm]
      obtain ⟨hle, -, -⟩ := digit_clear (N := N) (i := 2 * b + 1) V_pos
      rw [← bhi_eq_digit, ← hh] at hle
      have hmh : min h q ≤ h := min_le_left _ _
      have hsub : (h - min h q) * V ^ (2 * b + 1) = h * V ^ (2 * b + 1) - min h q * V ^ (2 * b + 1) :=
        Nat.sub_mul _ _ _
      have hle2 : min h q * V ^ (2 * b + 1) ≤ h * V ^ (2 * b + 1) := Nat.mul_le_mul_right _ hmh
      have key : N + 1 - (h - min h q) * V ^ (2 * b + 1) =
          (N - digit V N (2 * b + 1) * V ^ (2 * b + 1) + min h q * V ^ (2 * b + 1)) + 1 := by
        rw [← bhi_eq_digit, ← hh, hsub]; omega
      refine ⟨_, key, ?_⟩
      have hmV : min h q < V := lt_of_le_of_lt hmh hhV
      obtain ⟨r1, r2⟩ := digit_replace (N := N) (i := 2 * b + 1) V_pos hmV
      refine ⟨?_, ?_, fun b' hb' => ?_⟩
      · rw [blo_eq_digit, r2 _ (by omega), ← blo_eq_digit, ← hl]; exact hbox.1
      · rw [bhi_eq_digit, r1]; exact hmin
      · rw [blo_eq_digit, bhi_eq_digit, r2 _ (by omega), r2 _ (by omega), ← blo_eq_digit,
          ← bhi_eq_digit]
        exact ⟨rfl, rfl⟩
    · exfalso
      have hLL' : ((a + kp : ℕ) : ℝ) ≤ ((c + kn : ℕ) : ℝ) := by exact_mod_cast not_lt.mp hLL
      push_cast at hLL'
      have : (d : ℝ) < e := by exact_mod_cast (show d < e by omega)
      nlinarith

/-- One tightening step for a form, given the sums of the form as `pk a c d e`. -/
lemma step {X T : ℕ → ℝ} {P N ob b Q kp kn : ℕ} (hS : SemB X T P N ob) (hb : b < 3)
    (hbit : ob / 2 ^ b % 2 = 1)
    (hQ : ∃ a c d e : ℕ, Q = pk a c d e ∧ a < 2 ^ 30 ∧ c < 2 ^ 30 ∧ d < 2 ^ 30 ∧
      ((c + kn : ℕ) : ℝ) + e * (T b + 100000) < ((a + kp : ℕ) : ℝ) + d * (T b + 100000)) :
    ∃ N', tight1 (N + 1) b Q kp kn = N' + 1 ∧ SemB X T P N' ob := by
  obtain ⟨a, c, d, e, hQ, ha, hc, hd, hi⟩ := hQ
  have hZ : (2 : ℕ) ^ 30 < Z := by unfold Z; norm_num
  obtain ⟨N', h1, hU⟩ := tight1_sound (hS.2 b hb hbit) hQ (by omega) (by omega) (by omega) hi
  refine ⟨N', h1, ?_⟩
  have hbox : ∀ b', BoxSem N T b' → BoxSem N' T b' := by
    intro b' h'
    by_cases hb' : b' = b
    · subst hb'; exact ⟨hU.1, hU.2.1⟩
    · obtain ⟨e1, e2⟩ := hU.2.2 b' hb'
      unfold BoxSem; rw [e1, e2]; exact h'
  exact ⟨⟨hS.1.1, fun r hr h2 => hbox _ (hS.1.2 r hr h2)⟩, fun b' hb' hbit' => hbox _ (hS.2 b' hb' hbit')⟩

/-! ### The six steps of `tightB` -/

def t0 (P b B : ℕ) : ℕ := tight1 B b (cn P (B - 1) b 0 2 + cn P (B - 1) b 3 2) 400000 0
def t1 (P b B : ℕ) : ℕ := tight1 B b (cp P (B - 1) b 1 2 + cp P (B - 1) b 2 2) 0 400000
def t2 (P b B : ℕ) : ℕ := tight1 B b (cp P (B - 1) b 5 2 + cn P (B - 1) b 4 2) 200000 200000
def t3 (P b B : ℕ) : ℕ := tight1 B b ((cp P (B - 1) b 0 1 + cp P (B - 1) b 1 1 +
  (cp P (B - 1) b 3 1 + cp P (B - 1) b 4 1)) + (cn P (B - 1) b 2 1 + cn P (B - 1) b 5 1)) 200000 400000
def t4 (P b B : ℕ) : ℕ := tight1 B b ((cp P (B - 1) b 3 1 + cp P (B - 1) b 4 1) +
  (cn P (B - 1) b 0 1 + cn P (B - 1) b 1 1 + (cn P (B - 1) b 2 1 + cn P (B - 1) b 5 1))) 400000 200000
def t5 (P b B : ℕ) : ℕ := tight1 B b (cp P (B - 1) b 0 2 + cn P (B - 1) b 1 2) 218480 200000

lemma tightB_eq (P b B : ℕ) : tightB P b B = t5 P b (t4 P b (t3 P b (t2 P b (t1 P b (t0 P b B))))) :=
  rfl

/-- The specifications of the contributions, at a consistent state. -/
def Spec (X T : ℕ → ℝ) (P M b : ℕ) : Prop := ∀ r < 6, ∀ k ≤ 2,
  (∃ a c d e : ℕ, cp P M b r k = pk a c d e ∧ a < 2 ^ 25 ∧ c < 2 ^ 25 ∧ d ≤ 2 ∧ e ≤ 2 ∧
    (k : ℝ) * (X r + 100000) + c ≤ a + d * (T b + 100000) - e * (T b + 100000)) ∧
  (∃ a c d e : ℕ, cn P M b r k = pk a c d e ∧ a < 2 ^ 25 ∧ c < 2 ^ 25 ∧ d ≤ 2 ∧ e ≤ 2 ∧
    (c : ℝ) + e * (T b + 100000) - d * (T b + 100000) ≤ k * (X r + 100000) + a)

lemma spec_of {X T : ℕ → ℝ} (hX : InSimp X) {P M ob b : ℕ} (hM : SemB X T P M ob) : Spec X T P M b := by
  intro r hr k hk
  have hB := bnd_of_sem hX hM.1 r hr
  exact ⟨cp_spec hk (hM.1.1 r hr) hB.2, cn_spec hk (hM.1.1 r hr) hB.1⟩

section steps

variable {X T : ℕ → ℝ} {P N ob b : ℕ}

lemma t0_sound (hX : InSimp X) (hS : SemB X T P N ob) (hb : b < 3) (hbit : ob / 2 ^ b % 2 = 1) :
    ∃ N', t0 P b (N + 1) = N' + 1 ∧ SemB X T P N' ob := by
  have sp := spec_of (b := b) hX hS
  obtain ⟨f1, f2, f3, f4, f5, f6, -⟩ := hX
  simp only [t0, Nat.add_sub_cancel]
  refine step hS hb hbit ?_
  obtain ⟨a1, c1, d1, e1, q1, ha1, hc1, hd1, he1, i1⟩ := (sp 0 (by norm_num) 2 (by norm_num)).2
  obtain ⟨a2, c2, d2, e2, q2, ha2, hc2, hd2, he2, i2⟩ := (sp 3 (by norm_num) 2 (by norm_num)).2
  refine ⟨a1 + a2, c1 + c2, d1 + d2, e1 + e2, by rw [q1, q2]; simp only [pk]; ring, by omega, by omega, by omega, ?_⟩
  push_cast at i1 i2 ⊢
  linarith

lemma t1_sound (hX : InSimp X) (hS : SemB X T P N ob) (hb : b < 3) (hbit : ob / 2 ^ b % 2 = 1) :
    ∃ N', t1 P b (N + 1) = N' + 1 ∧ SemB X T P N' ob := by
  have sp := spec_of (b := b) hX hS
  obtain ⟨f1, f2, f3, f4, f5, f6, -⟩ := hX
  simp only [t1, Nat.add_sub_cancel]
  refine step hS hb hbit ?_
  obtain ⟨a1, c1, d1, e1, q1, ha1, hc1, hd1, he1, i1⟩ := (sp 1 (by norm_num) 2 (by norm_num)).1
  obtain ⟨a2, c2, d2, e2, q2, ha2, hc2, hd2, he2, i2⟩ := (sp 2 (by norm_num) 2 (by norm_num)).1
  refine ⟨a1 + a2, c1 + c2, d1 + d2, e1 + e2, by rw [q1, q2]; simp only [pk]; ring, by omega, by omega, by omega, ?_⟩
  push_cast at i1 i2 ⊢
  linarith

lemma t2_sound (hX : InSimp X) (hS : SemB X T P N ob) (hb : b < 3) (hbit : ob / 2 ^ b % 2 = 1) :
    ∃ N', t2 P b (N + 1) = N' + 1 ∧ SemB X T P N' ob := by
  have sp := spec_of (b := b) hX hS
  obtain ⟨f1, f2, f3, f4, f5, f6, -⟩ := hX
  simp only [t2, Nat.add_sub_cancel]
  refine step hS hb hbit ?_
  obtain ⟨a1, c1, d1, e1, q1, ha1, hc1, hd1, he1, i1⟩ := (sp 5 (by norm_num) 2 (by norm_num)).1
  obtain ⟨a2, c2, d2, e2, q2, ha2, hc2, hd2, he2, i2⟩ := (sp 4 (by norm_num) 2 (by norm_num)).2
  refine ⟨a1 + a2, c1 + c2, d1 + d2, e1 + e2, by rw [q1, q2]; simp only [pk]; ring, by omega, by omega, by omega, ?_⟩
  push_cast at i1 i2 ⊢
  linarith

lemma t3_sound (hX : InSimp X) (hS : SemB X T P N ob) (hb : b < 3) (hbit : ob / 2 ^ b % 2 = 1) :
    ∃ N', t3 P b (N + 1) = N' + 1 ∧ SemB X T P N' ob := by
  have sp := spec_of (b := b) hX hS
  obtain ⟨f1, f2, f3, f4, f5, f6, -⟩ := hX
  simp only [t3, Nat.add_sub_cancel]
  refine step hS hb hbit ?_
  obtain ⟨a1, c1, d1, e1, q1, ha1, hc1, hd1, he1, i1⟩ := (sp 0 (by norm_num) 1 (by norm_num)).1
  obtain ⟨a2, c2, d2, e2, q2, ha2, hc2, hd2, he2, i2⟩ := (sp 1 (by norm_num) 1 (by norm_num)).1
  obtain ⟨a3, c3, d3, e3, q3, ha3, hc3, hd3, he3, i3⟩ := (sp 3 (by norm_num) 1 (by norm_num)).1
  obtain ⟨a4, c4, d4, e4, q4, ha4, hc4, hd4, he4, i4⟩ := (sp 4 (by norm_num) 1 (by norm_num)).1
  obtain ⟨a5, c5, d5, e5, q5, ha5, hc5, hd5, he5, i5⟩ := (sp 2 (by norm_num) 1 (by norm_num)).2
  obtain ⟨a6, c6, d6, e6, q6, ha6, hc6, hd6, he6, i6⟩ := (sp 5 (by norm_num) 1 (by norm_num)).2
  refine ⟨a1 + a2 + a3 + a4 + a5 + a6, c1 + c2 + c3 + c4 + c5 + c6, d1 + d2 + d3 + d4 + d5 + d6, e1 + e2 + e3 + e4 + e5 + e6, by rw [q1, q2, q3, q4, q5, q6]; simp only [pk]; ring, by omega, by omega, by omega, ?_⟩
  push_cast at i1 i2 i3 i4 i5 i6 ⊢
  linarith

lemma t4_sound (hX : InSimp X) (hS : SemB X T P N ob) (hb : b < 3) (hbit : ob / 2 ^ b % 2 = 1) :
    ∃ N', t4 P b (N + 1) = N' + 1 ∧ SemB X T P N' ob := by
  have sp := spec_of (b := b) hX hS
  obtain ⟨f1, f2, f3, f4, f5, f6, -⟩ := hX
  simp only [t4, Nat.add_sub_cancel]
  refine step hS hb hbit ?_
  obtain ⟨a1, c1, d1, e1, q1, ha1, hc1, hd1, he1, i1⟩ := (sp 3 (by norm_num) 1 (by norm_num)).1
  obtain ⟨a2, c2, d2, e2, q2, ha2, hc2, hd2, he2, i2⟩ := (sp 4 (by norm_num) 1 (by norm_num)).1
  obtain ⟨a3, c3, d3, e3, q3, ha3, hc3, hd3, he3, i3⟩ := (sp 0 (by norm_num) 1 (by norm_num)).2
  obtain ⟨a4, c4, d4, e4, q4, ha4, hc4, hd4, he4, i4⟩ := (sp 1 (by norm_num) 1 (by norm_num)).2
  obtain ⟨a5, c5, d5, e5, q5, ha5, hc5, hd5, he5, i5⟩ := (sp 2 (by norm_num) 1 (by norm_num)).2
  obtain ⟨a6, c6, d6, e6, q6, ha6, hc6, hd6, he6, i6⟩ := (sp 5 (by norm_num) 1 (by norm_num)).2
  refine ⟨a1 + a2 + a3 + a4 + a5 + a6, c1 + c2 + c3 + c4 + c5 + c6, d1 + d2 + d3 + d4 + d5 + d6, e1 + e2 + e3 + e4 + e5 + e6, by rw [q1, q2, q3, q4, q5, q6]; simp only [pk]; ring, by omega, by omega, by omega, ?_⟩
  push_cast at i1 i2 i3 i4 i5 i6 ⊢
  linarith

lemma t5_sound (hX : InSimp X) (hS : SemB X T P N ob) (hb : b < 3) (hbit : ob / 2 ^ b % 2 = 1) :
    ∃ N', t5 P b (N + 1) = N' + 1 ∧ SemB X T P N' ob := by
  have sp := spec_of (b := b) hX hS
  obtain ⟨f1, f2, f3, f4, f5, f6, -⟩ := hX
  simp only [t5, Nat.add_sub_cancel]
  refine step hS hb hbit ?_
  obtain ⟨a1, c1, d1, e1, q1, ha1, hc1, hd1, he1, i1⟩ := (sp 0 (by norm_num) 2 (by norm_num)).1
  obtain ⟨a2, c2, d2, e2, q2, ha2, hc2, hd2, he2, i2⟩ := (sp 1 (by norm_num) 2 (by norm_num)).2
  refine ⟨a1 + a2, c1 + c2, d1 + d2, e1 + e2, by rw [q1, q2]; simp only [pk]; ring, by omega, by omega, by omega, ?_⟩
  push_cast at i1 i2 ⊢
  linarith

lemma tightB_sound (hX : InSimp X) (hS : SemB X T P N ob) (hb : b < 3) (hbit : ob / 2 ^ b % 2 = 1) :
    ∃ N', tightB P b (N + 1) = N' + 1 ∧ SemB X T P N' ob := by
  rw [tightB_eq]
  obtain ⟨N0, e0, S0⟩ := t0_sound hX hS hb hbit
  rw [e0]
  obtain ⟨N1, e1, S1⟩ := t1_sound hX S0 hb hbit
  rw [e1]
  obtain ⟨N2, e2, S2⟩ := t2_sound hX S1 hb hbit
  rw [e2]
  obtain ⟨N3, e3, S3⟩ := t3_sound hX S2 hb hbit
  rw [e3]
  obtain ⟨N4, e4, S4⟩ := t4_sound hX S3 hb hbit
  rw [e4]
  exact t5_sound hX S4 hb hbit

end steps

/-- Tightening block `b` if it is opened. -/
def stage (P b ob B : ℕ) : ℕ := if ob / 2 ^ b % 2 = 1 then tightB P b B else B

lemma tighten_eq (P B ob : ℕ) : tighten P B ob =
    let B3 := stage P 2 ob (stage P 1 ob (stage P 0 ob (B + 1)))
    if B3 = 0 then 0 else if feas P (B3 - 1) = true then B3 else 0 := by
  simp [tighten, stage, nbeq, nmod, ndiv, nsub, nadd, cond_eq_ite]

lemma stage_sound {X T : ℕ → ℝ} (hX : InSimp X) {P N ob b : ℕ} (hS : SemB X T P N ob) (hb : b < 3) :
    ∃ N', stage P b ob (N + 1) = N' + 1 ∧ SemB X T P N' ob := by
  unfold stage
  split_ifs with hbit
  · exact tightB_sound hX hS hb hbit
  · exact ⟨N, rfl, hS⟩

/-- **Soundness of `tighten`.** -/
theorem tighten_sound {X T : ℕ → ℝ} (hX : InSimp X) {P B ob : ℕ} (hS : SemB X T P B ob) :
    ∃ N, tighten P B ob = N + 1 ∧ SemB X T P N ob := by
  obtain ⟨N0, e0, S0⟩ := stage_sound (b := 0) hX hS (by norm_num)
  obtain ⟨N1, e1, S1⟩ := stage_sound (b := 1) hX S0 (by norm_num)
  obtain ⟨N2, e2, S2⟩ := stage_sound (b := 2) hX S1 (by norm_num)
  have hf : feas P N2 = true := feas_of hX (bnd_of_sem hX S2.1)
  refine ⟨N2, ?_, S2⟩
  rw [tighten_eq]
  simp only [e0, e1, e2, Nat.add_sub_cancel, Nat.succ_ne_zero, if_false, hf, if_true]

end PolygonLines.S3
