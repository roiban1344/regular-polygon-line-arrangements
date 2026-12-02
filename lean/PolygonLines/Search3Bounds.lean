import PolygonLines.Search3Digits

/-!
# Soundness of the bounds of the search

Let `X : ℕ → ℝ` satisfy the six inequalities and the equation of the open simplex (`InSimp`), and
let a search state be consistent with `X` and with real parameters `T` (`PosSem`, `BoxSem`). Then the
bounds `lo`, `hi` of the state contain `X_r + OFF` (`lo_le`, `le_hi`), and the test `feas` succeeds
(`feas_of`). This is what makes the pruning of the search sound.
-/

namespace PolygonLines.S3

/-- The six inequalities and the equation satisfied by `X = 4620 x` on the open simplex. -/
def InSimp (X : ℕ → ℝ) : Prop :=
  0 < -2 * X 0 - 2 * X 3 ∧ 0 < 2 * X 1 + 2 * X 2 ∧ 0 < -2 * X 4 + 2 * X 5 ∧
  0 < X 0 + X 1 - X 2 + X 3 + X 4 - X 5 ∧ 0 < -X 0 - X 1 - X 2 + X 3 + X 4 - X 5 ∧
  0 < 18480 + 2 * X 0 - 2 * X 1 ∧ X 0 + X 1 + X 2 + X 3 + X 4 + X 5 = 0

/-- The range of each position on the open simplex. -/
lemma range_of {X : ℕ → ℝ} (h : InSimp X) {r : ℕ} (hr : r < 6) :
    (LOe r : ℝ) < X r + 100000 ∧ X r + 100000 < (HIe r : ℝ) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := h
  interval_cases r <;> simp [LOe, HIe] <;> constructor <;> linarith

/-- The meaning of the code `v` of position `r`: unassigned, a constant, or `c ± T_b`. -/
def PosSem (X T : ℕ → ℝ) (v r : ℕ) : Prop :=
  v = 0 ∨ (v % 4 = 1 ∧ X r = ((v / 4 : ℕ) : ℝ) - 100000) ∨
    (v % 4 = 2 ∧ X r = ((pc v : ℕ) : ℝ) - 100000 + (if ps v = 0 then T (pb v) else -T (pb v)))

/-- The box of an opened block contains its parameter. -/
def BoxSem (B : ℕ) (T : ℕ → ℝ) (b : ℕ) : Prop :=
  ((blo B b : ℕ) : ℝ) < T b + 100000 ∧ T b + 100000 < ((bhi B b : ℕ) : ℝ)

/-! ### The primitive operations as the usual ones -/

lemma nbeq (a b : ℕ) : Nat.beq a b = decide (a = b) := by
  rcases hb : Nat.beq a b with _ | _
  · simp [Nat.ne_of_beq_eq_false hb]
  · simp [Nat.eq_of_beq_eq_true hb]

lemma nblt (a b : ℕ) : Nat.blt a b = decide (a < b) := by
  rcases hb : Nat.blt a b with _ | _
  · have : ¬ a < b := fun h => by simp [Nat.blt_eq.mpr h] at hb
    simp [this]
  · simp [Nat.blt_eq.mp hb]

lemma nble (a b : ℕ) : Nat.ble a b = decide (a ≤ b) := by
  rcases hb : Nat.ble a b with _ | _
  · have : ¬ a ≤ b := fun h => by simp [Nat.ble_eq.mpr h] at hb
    simp [this]
  · simp [Nat.ble_eq.mp hb]

lemma nadd (a b : ℕ) : Nat.add a b = a + b := rfl
lemma nsub (a b : ℕ) : Nat.sub a b = a - b := rfl
lemma nmul (a b : ℕ) : Nat.mul a b = a * b := rfl
lemma ndiv (a b : ℕ) : Nat.div a b = a / b := rfl
lemma nmod (a b : ℕ) : Nat.mod a b = a % b := rfl
lemma npow (a b : ℕ) : Nat.pow a b = a ^ b := rfl

lemma cond_eq_ite {α : Type*} (p : Prop) [Decidable p] (x y : α) :
    (bif decide p then x else y) = if p then x else y := by
  by_cases h : p <;> simp [h]

lemma pos_lt (P r : ℕ) : pos P r < W := Nat.mod_lt _ (by unfold W; norm_num)
lemma pc_lt (v : ℕ) : pc v < V := Nat.mod_lt _ (by unfold V; norm_num)
lemma blo_lt (B b : ℕ) : blo B b < V := Nat.mod_lt _ (by unfold V; norm_num)
lemma bhi_lt (B b : ℕ) : bhi B b < V := Nat.mod_lt _ (by unfold V; norm_num)

lemma lo_eq (P B r : ℕ) : lo P B r =
    if pos P r = 0 then LOe r else if pos P r % 4 = 1 then pos P r / 4
    else if ps (pos P r) = 0 then pc (pos P r) + blo B (pb (pos P r)) - 100000
    else pc (pos P r) + 100000 - bhi B (pb (pos P r)) := by
  simp only [lo, nbeq, nadd, nsub, nmod, ndiv, cond_eq_ite, OFF]

lemma hi_eq (P B r : ℕ) : hi P B r =
    if pos P r = 0 then HIe r else if pos P r % 4 = 1 then pos P r / 4
    else if ps (pos P r) = 0 then pc (pos P r) + bhi B (pb (pos P r)) - 100000
    else pc (pos P r) + 100000 - blo B (pb (pos P r)) := by
  simp only [hi, nbeq, nadd, nsub, nmod, ndiv, cond_eq_ite, OFF]

lemma lo_le {X T : ℕ → ℝ} (hX : InSimp X) {P B r : ℕ} (hr : r < 6) (hp : PosSem X T (pos P r) r)
    (hb : pos P r % 4 = 2 → BoxSem B T (pb (pos P r))) :
    ((lo P B r : ℕ) : ℝ) ≤ X r + 100000 := by
  obtain ⟨hlo, -⟩ := range_of hX hr
  have h0' : (0 : ℝ) ≤ LOe r := Nat.cast_nonneg _
  rw [lo_eq]
  rcases hp with h0 | ⟨h1, hx⟩ | ⟨h2, hx⟩
  · rw [if_pos h0]; exact hlo.le
  · rw [if_neg (by omega), if_pos h1, hx]; linarith
  · rw [if_neg (by omega), if_neg (by omega)]
    obtain ⟨bl, bh⟩ := hb h2
    split_ifs at hx ⊢ with hs
    · rcases le_or_gt 100000 (pc (pos P r) + blo B (pb (pos P r))) with hc | hc
      · rw [Nat.cast_sub hc]; push_cast; linarith
      · rw [Nat.sub_eq_zero_of_le hc.le]; push_cast; linarith
    · rcases le_or_gt (bhi B (pb (pos P r))) (pc (pos P r) + 100000) with hc | hc
      · rw [Nat.cast_sub hc]; push_cast; linarith
      · rw [Nat.sub_eq_zero_of_le hc.le]; push_cast; linarith

lemma le_hi {X T : ℕ → ℝ} (hX : InSimp X) {P B r : ℕ} (hr : r < 6) (hp : PosSem X T (pos P r) r)
    (hb : pos P r % 4 = 2 → BoxSem B T (pb (pos P r))) :
    X r + 100000 ≤ ((hi P B r : ℕ) : ℝ) := by
  obtain ⟨hlo, hhi⟩ := range_of hX hr
  have h0' : (0 : ℝ) ≤ LOe r := Nat.cast_nonneg _
  rw [hi_eq]
  rcases hp with h0 | ⟨h1, hx⟩ | ⟨h2, hx⟩
  · rw [if_pos h0]; exact hhi.le
  · rw [if_neg (by omega), if_pos h1, hx]; linarith
  · rw [if_neg (by omega), if_neg (by omega)]
    obtain ⟨bl, bh⟩ := hb h2
    split_ifs at hx ⊢ with hs
    · rcases le_or_gt 100000 (pc (pos P r) + bhi B (pb (pos P r))) with hc | hc
      · rw [Nat.cast_sub hc]; push_cast; linarith
      · exfalso
        have : ((pc (pos P r) : ℕ) : ℝ) + bhi B (pb (pos P r)) < 100000 := by exact_mod_cast hc
        linarith
    · rcases le_or_gt (blo B (pb (pos P r))) (pc (pos P r) + 100000) with hc | hc
      · rw [Nat.cast_sub hc]; push_cast; linarith
      · exfalso
        have : ((pc (pos P r) : ℕ) : ℝ) + 100000 < blo B (pb (pos P r)) := by exact_mod_cast hc
        linarith

/-- The bounds hold at every position. -/
def Bnd (X : ℕ → ℝ) (P B : ℕ) : Prop :=
  ∀ r < 6, ((lo P B r : ℕ) : ℝ) ≤ X r + 100000 ∧ X r + 100000 ≤ ((hi P B r : ℕ) : ℝ)

lemma feas_of {X : ℕ → ℝ} (hX : InSimp X) {P B : ℕ} (h : Bnd X P B) : feas P B = true := by
  obtain ⟨f1, f2, f3, f4, f5, f6, f7⟩ := hX
  obtain ⟨l0, h0⟩ := h 0 (by norm_num)
  obtain ⟨l1, h1⟩ := h 1 (by norm_num)
  obtain ⟨l2, h2⟩ := h 2 (by norm_num)
  obtain ⟨l3, h3⟩ := h 3 (by norm_num)
  obtain ⟨l4, h4⟩ := h 4 (by norm_num)
  obtain ⟨l5, h5⟩ := h 5 (by norm_num)
  simp only [feas, nblt, nble, nadd, nmul, add3, add4, add6, Bool.and_eq_true, decide_eq_true_eq]
  refine ⟨⟨⟨⟨⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩ <;>
    (first | rw [← Nat.cast_lt (α := ℝ)] | rw [← Nat.cast_le (α := ℝ)]) <;> push_cast <;> linarith

end PolygonLines.S3
