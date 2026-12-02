import PolygonLines.FloorSum
import Mathlib.Data.List.GetD

/-!
# Lattice points of a polygon by slices

Constraints `e₁ x + e₂ y + g > 0` (`g = q γ`) on integer points `(x, y)`. On a range of `x` where a lower
constraint `L` (`e₂ > 0`) and an upper constraint `U` (`e₂ < 0`) dominate all others, the number of `y`
is the number of integers strictly between the two bounds (`card_slice`).
-/

namespace PolygonLines.FL

open Finset

/-- A constraint `e₁ x + e₂ y + q γ > 0`. -/
structure Cons where
  e1 : ℤ
  e2 : ℤ
  γ : ℤ

/-- The constraint holds at `(x, y)` for `q`. -/
def Cons.holds (c : Cons) (q x y : ℤ) : Prop := 0 < c.e1 * x + c.e2 * y + q * c.γ

/-- The integers strictly between `-(e₁ x + qγ)/e₂` (lower, `e₂ > 0`) and `(e₁' x + qγ')/(-e₂')`
(upper, `e₂' < 0`): their number is `⌈U⌉ - ⌊L⌋ - 1`. -/
def sliceCount (cL cU : Cons) (q x : ℤ) : ℤ :=
  -((-(cU.e1 * x + q * cU.γ)) / (-cU.e2)) - (-(cL.e1 * x + q * cL.γ)) / cL.e2 - 1

lemma lower_iff {c : Cons} (hc : 0 < c.e2) {q x y : ℤ} :
    c.holds q x y ↔ (-(c.e1 * x + q * c.γ)) / c.e2 < y := by
  unfold Cons.holds
  rw [Int.ediv_lt_iff_lt_mul hc]; constructor <;> intro h <;> nlinarith

lemma upper_iff {c : Cons} (hc : c.e2 < 0) {q x y : ℤ} :
    c.holds q x y ↔ y < -((-(c.e1 * x + q * c.γ)) / (-c.e2)) := by
  unfold Cons.holds
  rw [lt_neg, Int.ediv_lt_iff_lt_mul (by omega)]; constructor <;> intro h <;> nlinarith

/-- **The number of points on a slice.** If `L` and `U` dominate the other constraints at `x` (every
`y` satisfying `L` and `U` satisfies all), the `y` with all constraints are the integers between. -/
theorem card_slice (cs : List Cons) (cL cU : Cons) (hL : 0 < cL.e2) (hU : cU.e2 < 0) (hLm : cL ∈ cs)
    (hUm : cU ∈ cs) {q x : ℤ} (hdom : ∀ y, cL.holds q x y → cU.holds q x y → ∀ c ∈ cs, c.holds q x y)
    (Y : Finset ℤ) (hY : ∀ y, y ∈ Y ↔ ∀ c ∈ cs, c.holds q x y) :
    (Y.card : ℤ) = max 0 (sliceCount cL cU q x) := by
  have : Y = Finset.Ioo ((-(cL.e1 * x + q * cL.γ)) / cL.e2) (-((-(cU.e1 * x + q * cU.γ)) / (-cU.e2))) := by
    ext y
    rw [hY, Finset.mem_Ioo, ← lower_iff hL, ← upper_iff hU]
    constructor
    · intro h; exact ⟨h cL hLm, h cU hUm⟩
    · rintro ⟨h1, h2⟩; exact hdom y h1 h2
  rw [this, Int.card_Ioo, sliceCount]
  omega

/-! ### Pieces -/

/-- A piece of the range of `x`: `zl q < x ≤ zh q` (or `< zh q` for the last piece), with the
indices of the dominating lower and upper constraints. Rationals `z = zn / zd` with `zd > 0`. -/
structure Piece where
  zln : ℤ
  zld : ℤ
  zhn : ℤ
  zhd : ℤ
  iL : ℕ
  iU : ℕ
  last : Bool

/-- `x` is in the piece. -/
def Piece.mem (P : Piece) (q x : ℤ) : Prop :=
  q * P.zln < x * P.zld ∧ (if P.last then x * P.zhd < q * P.zhn else x * P.zhd ≤ q * P.zhn)

/-- `e₂ʟ (e₁ᶜ zn + γᶜ zd) - e₂ᶜ (e₁ʟ zn + γʟ zd)`: at `x = q zn / zd` the lower bound of `L` is at
least that of `c` when this is `≥ 0`. -/
def domL (L c : Cons) (zn zd : ℤ) : ℤ := L.e2 * (c.e1 * zn + c.γ * zd) - c.e2 * (L.e1 * zn + L.γ * zd)

/-- The same for upper bounds: the upper bound of `U` is at most that of `c`. -/
def domU (U c : Cons) (zn zd : ℤ) : ℤ := c.e2 * (U.e1 * zn + U.γ * zd) - U.e2 * (c.e1 * zn + c.γ * zd)

/-- `e₂ʟ (e₁ᵤ zn + γᵤ zd) - e₂ᵤ (e₁ʟ zn + γʟ zd)`: positive when the upper bound is above the lower
bound at `x = q zn / zd`. -/
def gap (L U : Cons) (zn zd : ℤ) : ℤ := L.e2 * (U.e1 * zn + U.γ * zd) - U.e2 * (L.e1 * zn + L.γ * zd)

/-- The default constraint. -/
def Cons.zero : Cons := ⟨0, 0, 0⟩

/-- The checks of a piece against all constraints. -/
def checkPiece (cs : List Cons) (P : Piece) : Bool :=
  let L := cs.getD P.iL Cons.zero
  let U := cs.getD P.iU Cons.zero
  decide (0 < P.zld) && decide (0 < P.zhd) && decide (P.zln * P.zhd < P.zhn * P.zld) &&
  decide (0 < L.e2) && decide (U.e2 < 0) && decide (P.iL < cs.length) && decide (P.iU < cs.length) &&
  cs.all (fun c =>
    if 0 < c.e2 then decide (0 ≤ domL L c P.zln P.zld) && decide (0 ≤ domL L c P.zhn P.zhd)
    else if c.e2 < 0 then decide (0 ≤ domU U c P.zln P.zld) && decide (0 ≤ domU U c P.zhn P.zhd)
    else decide (0 ≤ c.e1 * P.zln + c.γ * P.zld) &&
      (if P.last then decide (0 ≤ c.e1 * P.zhn + c.γ * P.zhd) &&
          decide (0 < c.e1 * P.zln + c.γ * P.zld ∨ 0 < c.e1 * P.zhn + c.γ * P.zhd)
        else decide (0 < c.e1 * P.zhn + c.γ * P.zhd))) &&
  -- the upper bound is above the lower bound inside the piece
  decide (0 ≤ gap L U P.zln P.zld) &&
  (if P.last then decide (0 ≤ gap L U P.zhn P.zhd) && decide (0 < gap L U P.zln P.zld ∨ 0 < gap L U P.zhn P.zhd)
    else decide (0 < gap L U P.zhn P.zhd))

/-- A linear function nonnegative at the ends of an interval is nonnegative inside. -/
lemma lin_nonneg {A B q x zln zld zhn zhd : ℤ} (hq : 0 < q) (hzld : 0 < zld) (hzhd : 0 < zhd)
    (hz : zln * zhd < zhn * zld) (h1 : 0 ≤ A * zln + B * zld) (h2 : 0 ≤ A * zhn + B * zhd)
    (hx1 : q * zln < x * zld) (hx2 : x * zhd ≤ q * zhn) : 0 ≤ A * x + B * q := by
  have key : (A * x + B * q) * (zhn * zld - zln * zhd) =
      (x * zld - q * zln) * (A * zhn + B * zhd) + (q * zhn - x * zhd) * (A * zln + B * zld) := by ring
  have hpos : 0 < zhn * zld - zln * zhd := by linarith
  have : 0 ≤ (A * x + B * q) * (zhn * zld - zln * zhd) := by
    rw [key]; exact add_nonneg (mul_nonneg (by linarith) h2) (mul_nonneg (by linarith) h1)
  exact nonneg_of_mul_nonneg_left this hpos

/-- A linear function nonnegative at the ends and positive at one end is positive strictly inside
(towards that end). -/
lemma lin_pos {A B q x zln zld zhn zhd : ℤ} (hq : 0 < q) (hzld : 0 < zld) (hzhd : 0 < zhd)
    (hz : zln * zhd < zhn * zld) (h1 : 0 ≤ A * zln + B * zld) (h2 : 0 ≤ A * zhn + B * zhd)
    (hx1 : q * zln < x * zld) (hx2 : x * zhd ≤ q * zhn)
    (hs : 0 < A * zhn + B * zhd ∨ (0 < A * zln + B * zld ∧ x * zhd < q * zhn)) : 0 < A * x + B * q := by
  have key : (A * x + B * q) * (zhn * zld - zln * zhd) =
      (x * zld - q * zln) * (A * zhn + B * zhd) + (q * zhn - x * zhd) * (A * zln + B * zld) := by ring
  have hpos : 0 < zhn * zld - zln * zhd := by linarith
  have : 0 < (A * x + B * q) * (zhn * zld - zln * zhd) := by
    rw [key]
    rcases hs with hs | ⟨hs, hx⟩
    · exact add_pos_of_pos_of_nonneg (mul_pos (by linarith) hs) (mul_nonneg (by linarith) h1)
    · exact add_pos_of_nonneg_of_pos (mul_nonneg (by linarith) h2) (mul_pos (by linarith) hs)
  exact pos_of_mul_pos_left this hpos.le

lemma sliceCount_nonneg {a b c e : ℤ} (hb : 0 < b) (he : 0 < e) (h : b * c < a * e) :
    0 ≤ -((-a) / b) - c / e - 1 := by
  have h1 := Int.ediv_mul_le (-a) hb.ne'
  have h2 := Int.ediv_mul_le c he.ne'
  by_contra hcon
  push Not at hcon
  have h3 : -(c / e) ≤ (-a) / b := by omega
  have h4 : -(c / e) * b ≤ (-a) / b * b := mul_le_mul_of_nonneg_right h3 hb.le
  nlinarith

/-- **A slice inside a piece.** -/
theorem piece_slice (cs : List Cons) (P : Piece) (h : checkPiece cs P = true) {q x : ℤ} (hq : 0 < q)
    (hx : P.mem q x) :
    (∀ y, ((cs.getD P.iL Cons.zero).holds q x y ∧ (cs.getD P.iU Cons.zero).holds q x y) ↔
      ∀ c ∈ cs, c.holds q x y) ∧
    0 ≤ sliceCount (cs.getD P.iL Cons.zero) (cs.getD P.iU Cons.zero) q x := by
  simp only [checkPiece, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨hzld, hzhd⟩, hz⟩, hL⟩, hU⟩, hiL⟩, hiU⟩, hall⟩, hg1⟩, hg2⟩ := h
  set L := cs.getD P.iL Cons.zero with hLdef
  set U := cs.getD P.iU Cons.zero with hUdef
  have hLm : L ∈ cs := by rw [hLdef, List.getD_eq_getElem _ _ hiL]; exact List.getElem_mem _
  have hUm : U ∈ cs := by rw [hUdef, List.getD_eq_getElem _ _ hiU]; exact List.getElem_mem _
  obtain ⟨hx1, hx2⟩ := hx
  have hx2' : x * P.zhd ≤ q * P.zhn := by split_ifs at hx2 <;> linarith
  refine ⟨fun y => ⟨fun ⟨hLy, hUy⟩ c hc => ?_, fun hall' => ⟨hall' L hLm, hall' U hUm⟩⟩, ?_⟩
  · have hcc := hall c hc
    unfold Cons.holds at hLy hUy ⊢
    by_cases he1 : 0 < c.e2
    · rw [if_pos he1] at hcc
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hcc
      have hD := lin_nonneg (A := L.e2 * c.e1 - c.e2 * L.e1) (B := L.e2 * c.γ - c.e2 * L.γ) hq hzld hzhd hz
        (by unfold domL at hcc; linarith [hcc.1]) (by unfold domL at hcc; linarith [hcc.2]) hx1 hx2'
      have : 0 < L.e2 * (c.e1 * x + c.e2 * y + q * c.γ) := by nlinarith
      exact pos_of_mul_pos_right this hL.le
    rw [if_neg he1] at hcc
    by_cases he2 : c.e2 < 0
    · rw [if_pos he2] at hcc
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hcc
      have hD := lin_nonneg (A := c.e2 * U.e1 - U.e2 * c.e1) (B := c.e2 * U.γ - U.e2 * c.γ) hq hzld hzhd hz
        (by unfold domU at hcc; linarith [hcc.1]) (by unfold domU at hcc; linarith [hcc.2]) hx1 hx2'
      have : 0 < (-U.e2) * (c.e1 * x + c.e2 * y + q * c.γ) := by nlinarith
      exact pos_of_mul_pos_right this (by linarith)
    · rw [if_neg he2] at hcc
      have hc0 : c.e2 = 0 := by omega
      rw [hc0, zero_mul, add_zero]
      by_cases hlast : P.last = true
      · simp only [hlast, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at hcc hx2
        have := lin_pos (A := c.e1) (B := c.γ) hq hzld hzhd hz hcc.1 hcc.2.1 hx1 hx2'
          (by rcases hcc.2.2 with h' | h'
              · exact Or.inr ⟨h', hx2⟩
              · exact Or.inl h')
        linarith
      · simp only [hlast, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at hcc
        have := lin_pos (A := c.e1) (B := c.γ) hq hzld hzhd hz hcc.1 hcc.2.le hx1 hx2' (Or.inl hcc.2)
        linarith
  · have hgap : 0 < (L.e2 * U.e1 - U.e2 * L.e1) * x + (L.e2 * U.γ - U.e2 * L.γ) * q := by
      unfold gap at hg1 hg2
      by_cases hlast : P.last = true
      · simp only [hlast, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at hg2 hx2
        exact lin_pos hq hzld hzhd hz (by linarith) (by linarith [hg2.1]) hx1 hx2'
          (by rcases hg2.2 with h' | h'
              · exact Or.inr ⟨by linarith, hx2⟩
              · exact Or.inl (by linarith))
      · simp only [hlast, Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq] at hg2
        exact lin_pos hq hzld hzhd hz (by linarith) (by linarith) hx1 hx2' (Or.inl (by linarith))
    unfold sliceCount
    apply sliceCount_nonneg (a := U.e1 * x + q * U.γ) (b := -U.e2) (c := -(L.e1 * x + q * L.γ)) (e := L.e2)
      (by linarith) hL
    nlinarith

/-! ### The whole polygon -/

/-- Both bounds hold only where the gap is positive. -/
lemma gap_pos {L U : Cons} (hL : 0 < L.e2) (hU : U.e2 < 0) {q x y : ℤ} (h1 : L.holds q x y)
    (h2 : U.holds q x y) :
    0 < (L.e2 * U.e1 - U.e2 * L.e1) * x + (L.e2 * U.γ - U.e2 * L.γ) * q := by
  unfold Cons.holds at h1 h2
  nlinarith

/-- An emptiness certificate at an end: a pair of constraints (`kind = 0`, gap) or one constraint
with `e₂ = 0` (`kind = 1`); the linear form `A x + B q` is positive at every point. -/
structure EndCert where
  kind : ℕ
  i : ℕ
  j : ℕ

/-- The linear form of an end certificate. -/
def EndCert.form (cs : List Cons) (E : EndCert) : ℤ × ℤ :=
  let L := cs.getD E.i Cons.zero
  let U := cs.getD E.j Cons.zero
  if E.kind = 0 then (L.e2 * U.e1 - U.e2 * L.e1, L.e2 * U.γ - U.e2 * L.γ) else (L.e1, L.γ)

/-- The certificate is valid: the form is positive at every point. -/
def EndCert.valid (cs : List Cons) (E : EndCert) : Bool :=
  let L := cs.getD E.i Cons.zero
  let U := cs.getD E.j Cons.zero
  decide (E.i < cs.length) && decide (E.j < cs.length) &&
  (if E.kind = 0 then decide (0 < L.e2) && decide (U.e2 < 0) else decide (L.e2 = 0))

lemma EndCert.pos {cs : List Cons} {E : EndCert} (h : E.valid cs = true) {q x y : ℤ}
    (hall : ∀ c ∈ cs, c.holds q x y) : 0 < (E.form cs).1 * x + (E.form cs).2 * q := by
  unfold EndCert.valid at h
  unfold EndCert.form
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨hi, hj⟩, hk⟩ := h
  have hLm : cs.getD E.i Cons.zero ∈ cs := by rw [List.getD_eq_getElem _ _ hi]; exact List.getElem_mem _
  have hUm : cs.getD E.j Cons.zero ∈ cs := by rw [List.getD_eq_getElem _ _ hj]; exact List.getElem_mem _
  split_ifs at hk ⊢ with h0
  · simp only [Bool.and_eq_true, decide_eq_true_eq] at hk
    exact gap_pos hk.1 hk.2 (hall _ hLm) (hall _ hUm)
  · simp only [decide_eq_true_eq] at hk
    have := hall _ hLm
    unfold Cons.holds at this
    rw [hk] at this; linarith

/-- A polygon by slices: breakpoints `z₀ < ⋯ < z_m` and, for each piece, the dominating lower and
upper constraints; certificates of emptiness left of `z₀` and right of `z_m`. -/
structure PolyData where
  zs : List (ℤ × ℤ)
  lu : List (ℕ × ℕ)
  left : EndCert
  right : EndCert

/-- The piece `j`. -/
def PolyData.piece (D : PolyData) (j : ℕ) : Piece :=
  ⟨(D.zs.getD j (0, 1)).1, (D.zs.getD j (0, 1)).2, (D.zs.getD (j + 1) (0, 1)).1,
    (D.zs.getD (j + 1) (0, 1)).2, (D.lu.getD j (0, 0)).1, (D.lu.getD j (0, 0)).2, j + 1 == D.lu.length⟩

/-- The checks of a polygon. -/
def checkPoly (cs : List Cons) (D : PolyData) : Bool :=
  let m := D.lu.length
  let z0 := D.zs.getD 0 (0, 1)
  let zm := D.zs.getD m (0, 1)
  decide (0 < m) && D.zs.length == m + 1 &&
  (List.range m).all (fun j => checkPiece cs (D.piece j)) &&
  D.left.valid cs && decide (0 ≤ (D.left.form cs).1) &&
    decide ((D.left.form cs).1 * z0.1 + (D.left.form cs).2 * z0.2 ≤ 0) &&
  D.right.valid cs && decide ((D.right.form cs).1 ≤ 0) &&
    decide ((D.right.form cs).1 * zm.1 + (D.right.form cs).2 * zm.2 ≤ 0)

/-- The `x` of the piece `j`. -/
def xrange (P : Piece) (q : ℤ) : Finset ℤ :=
  if P.last then Finset.Ioo ((q * P.zln) / P.zld) (-((-(q * P.zhn)) / P.zhd))
  else Finset.Ioc ((q * P.zln) / P.zld) ((q * P.zhn) / P.zhd)

lemma mem_xrange {P : Piece} (h1 : 0 < P.zld) (h2 : 0 < P.zhd) {q x : ℤ} :
    x ∈ xrange P q ↔ P.mem q x := by
  unfold xrange Piece.mem
  split_ifs with hl
  · rw [Finset.mem_Ioo, Int.ediv_lt_iff_lt_mul h1, lt_neg, Int.ediv_lt_iff_lt_mul h2]
    constructor <;> rintro ⟨a, b⟩ <;> exact ⟨by linarith, by linarith⟩
  · rw [Finset.mem_Ioc, Int.ediv_lt_iff_lt_mul h1, Int.le_ediv_iff_mul_le h2]
    try (constructor <;> rintro ⟨a, b⟩ <;> exact ⟨by linarith, by linarith⟩)

/-- The `y` of a slice. -/
def yrange (L U : Cons) (q x : ℤ) : Finset ℤ :=
  Finset.Ioo ((-(L.e1 * x + q * L.γ)) / L.e2) (-((-(U.e1 * x + q * U.γ)) / (-U.e2)))

/-- The lattice points of the polygon. -/
def polyPoints (cs : List Cons) (D : PolyData) (q : ℤ) : Finset (ℤ × ℤ) :=
  (range D.lu.length).biUnion (fun j => (xrange (D.piece j) q).biUnion (fun x =>
    (yrange (cs.getD (D.piece j).iL Cons.zero) (cs.getD (D.piece j).iU Cons.zero) q x).image (fun y => (x, y))))

section poly

variable {cs : List Cons} {D : PolyData}

/-- The facts checked by `checkPoly`. -/
lemma checkPoly_spec (h : checkPoly cs D = true) :
    0 < D.lu.length ∧ D.zs.length = D.lu.length + 1 ∧
    (∀ j < D.lu.length, checkPiece cs (D.piece j) = true) ∧
    D.left.valid cs = true ∧ 0 ≤ (D.left.form cs).1 ∧
    (D.left.form cs).1 * (D.zs.getD 0 (0, 1)).1 + (D.left.form cs).2 * (D.zs.getD 0 (0, 1)).2 ≤ 0 ∧
    D.right.valid cs = true ∧ (D.right.form cs).1 ≤ 0 ∧
    (D.right.form cs).1 * (D.zs.getD D.lu.length (0, 1)).1 +
      (D.right.form cs).2 * (D.zs.getD D.lu.length (0, 1)).2 ≤ 0 := by
  simp only [checkPoly, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, List.all_eq_true,
    List.mem_range] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩ := h
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩

lemma piece_facts {P : Piece} (h : checkPiece cs P = true) :
    0 < P.zld ∧ 0 < P.zhd ∧ P.zln * P.zhd < P.zhn * P.zld := by
  simp only [checkPiece, Bool.and_eq_true, decide_eq_true_eq] at h
  exact ⟨h.1.1.1.1.1.1.1.1.1, h.1.1.1.1.1.1.1.1.2, h.1.1.1.1.1.1.1.2⟩

/-- The breakpoints increase. -/
lemma z_le (h : checkPoly cs D = true) {i k : ℕ} (hik : i ≤ k) (hk : k ≤ D.lu.length) :
    (D.zs.getD i (0, 1)).1 * (D.zs.getD k (0, 1)).2 ≤ (D.zs.getD k (0, 1)).1 * (D.zs.getD i (0, 1)).2 ∧
      0 < (D.zs.getD k (0, 1)).2 := by
  obtain ⟨hm, -, hp, -⟩ := checkPoly_spec h
  have hd : ∀ j ≤ D.lu.length, 0 < (D.zs.getD j (0, 1)).2 := by
    intro j hj
    rcases Nat.lt_or_ge j D.lu.length with h' | h'
    · exact (piece_facts (hp j h')).1
    · have := (piece_facts (hp (j - 1) (by omega))).2.1
      simpa [PolyData.piece, show j - 1 + 1 = j by omega] using this
  induction k, hik using Nat.le_induction with
  | base => exact ⟨le_of_eq (by ring), hd i (by omega)⟩
  | succ k hik ih =>
    obtain ⟨ih1, ih2⟩ := ih (by omega)
    have := piece_facts (hp k (by omega))
    simp only [PolyData.piece] at this
    obtain ⟨a1, a2, a3⟩ := this
    refine ⟨?_, a2⟩
    have hdi := hd i (by omega)
    nlinarith

/-- **The lattice points of the polygon.** -/
theorem mem_polyPoints (h : checkPoly cs D = true) {q : ℤ} (hq : 0 < q) {x y : ℤ} :
    (x, y) ∈ polyPoints cs D q ↔ ∀ c ∈ cs, c.holds q x y := by
  obtain ⟨hm, hzl, hp, hlv, hlA, hlz, hrv, hrA, hrz⟩ := checkPoly_spec h
  constructor
  · intro hxy
    simp only [polyPoints, Finset.mem_biUnion, Finset.mem_range, Finset.mem_image] at hxy
    obtain ⟨j, hj, x', hx', y', hy', he⟩ := hxy
    simp only [Prod.mk.injEq] at he
    obtain ⟨rfl, rfl⟩ := he
    have hpj := hp j hj
    obtain ⟨f1, f2, -⟩ := piece_facts hpj
    have hmem := (mem_xrange f1 f2).mp hx'
    obtain ⟨hiff, -⟩ := piece_slice cs _ hpj hq hmem
    apply (hiff y').mp
    have hL : 0 < (cs.getD (D.piece j).iL Cons.zero).e2 := by
      simp only [checkPiece, Bool.and_eq_true, decide_eq_true_eq] at hpj; exact hpj.1.1.1.1.1.1.2
    have hU : (cs.getD (D.piece j).iU Cons.zero).e2 < 0 := by
      simp only [checkPiece, Bool.and_eq_true, decide_eq_true_eq] at hpj; exact hpj.1.1.1.1.1.2
    rw [yrange, Finset.mem_Ioo] at hy'
    exact ⟨(lower_iff hL).mpr hy'.1, (upper_iff hU).mpr hy'.2⟩
  · intro hall
    -- the left and right ends
    have hl := EndCert.pos hlv hall
    have hr := EndCert.pos hrv hall
    obtain ⟨-, hz0d⟩ := z_le h (le_refl 0) (Nat.zero_le _)
    obtain ⟨-, hzmd⟩ := z_le h (le_refl D.lu.length) le_rfl
    have hx0 : q * (D.zs.getD 0 (0, 1)).1 < x * (D.zs.getD 0 (0, 1)).2 := by
      by_contra hc; push Not at hc; nlinarith
    have hxm : x * (D.zs.getD D.lu.length (0, 1)).2 < q * (D.zs.getD D.lu.length (0, 1)).1 := by
      by_contra hc; push Not at hc; nlinarith
    -- the piece of `x`
    classical
    have hex : ∃ j, (x * (D.zs.getD (j + 1) (0, 1)).2 ≤ q * (D.zs.getD (j + 1) (0, 1)).1 ∨ j + 1 = D.lu.length) :=
      ⟨D.lu.length - 1, Or.inr (by omega)⟩
    set j := Nat.find hex with hjdef
    have hjP := Nat.find_spec hex
    have hjm : j < D.lu.length := by
      by_contra hc; push Not at hc
      have := Nat.find_min' hex (show (x * (D.zs.getD (D.lu.length - 1 + 1) (0, 1)).2 ≤
        q * (D.zs.getD (D.lu.length - 1 + 1) (0, 1)).1 ∨ D.lu.length - 1 + 1 = D.lu.length) from Or.inr (by omega))
      omega
    have hlow : q * (D.piece j).zln < x * (D.piece j).zld := by
      simp only [PolyData.piece]
      rcases Nat.eq_zero_or_pos j with h0 | h0
      · rw [h0]; exact hx0
      · have := Nat.find_min hex (show j - 1 < j by omega)
        push Not at this
        simpa [show j - 1 + 1 = j by omega] using this.1
    have hupp : if (D.piece j).last then x * (D.piece j).zhd < q * (D.piece j).zhn
        else x * (D.piece j).zhd ≤ q * (D.piece j).zhn := by
      simp only [PolyData.piece, beq_iff_eq]
      split_ifs with hlast
      · rw [hlast]; exact hxm
      · rcases hjP with h' | h'
        · exact h'
        · exact absurd h' hlast
    have hmem : (D.piece j).mem q x := ⟨hlow, hupp⟩
    have hpj := hp j hjm
    obtain ⟨f1, f2, -⟩ := piece_facts hpj
    have hL : 0 < (cs.getD (D.piece j).iL Cons.zero).e2 := by
      simp only [checkPiece, Bool.and_eq_true, decide_eq_true_eq] at hpj; exact hpj.1.1.1.1.1.1.2
    have hU : (cs.getD (D.piece j).iU Cons.zero).e2 < 0 := by
      simp only [checkPiece, Bool.and_eq_true, decide_eq_true_eq] at hpj; exact hpj.1.1.1.1.1.2
    have hiL : (D.piece j).iL < cs.length := by
      simp only [checkPiece, Bool.and_eq_true, decide_eq_true_eq] at hpj; exact hpj.1.1.1.1.2
    have hiU : (D.piece j).iU < cs.length := by
      simp only [checkPiece, Bool.and_eq_true, decide_eq_true_eq] at hpj; exact hpj.1.1.1.2
    simp only [polyPoints, Finset.mem_biUnion, Finset.mem_range, Finset.mem_image]
    refine ⟨j, hjm, x, (mem_xrange f1 f2).mpr hmem, y, ?_, rfl⟩
    rw [yrange, Finset.mem_Ioo]
    exact ⟨(lower_iff hL).mp (hall _ (by rw [List.getD_eq_getElem _ _ hiL]; exact List.getElem_mem _)),
      (upper_iff hU).mp (hall _ (by rw [List.getD_eq_getElem _ _ hiU]; exact List.getElem_mem _))⟩

/-- **The number of lattice points of the polygon.** -/
theorem card_polyPoints (h : checkPoly cs D = true) {q : ℤ} (hq : 0 < q) :
    ((polyPoints cs D q).card : ℤ) = ∑ j ∈ range D.lu.length, ∑ x ∈ xrange (D.piece j) q,
      sliceCount (cs.getD (D.piece j).iL Cons.zero) (cs.getD (D.piece j).iU Cons.zero) q x := by
  obtain ⟨hm, hzl, hp, -⟩ := checkPoly_spec h
  unfold polyPoints
  rw [Finset.card_biUnion]
  · push_cast
    apply Finset.sum_congr rfl
    intro j hj
    have hpj := hp j (Finset.mem_range.mp hj)
    obtain ⟨f1, f2, -⟩ := piece_facts hpj
    rw [Finset.card_biUnion]
    · push_cast
      apply Finset.sum_congr rfl
      intro x hx
      rw [Finset.card_image_of_injective _ (fun a b hab => by simpa using hab), yrange, Int.card_Ioo]
      obtain ⟨-, hnn⟩ := piece_slice cs _ hpj hq ((mem_xrange f1 f2).mp hx)
      unfold sliceCount at hnn ⊢
      omega
    · intro x _ x' _ hxx'
      simp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro p hp1 hp2
      simp only [Finset.mem_image] at hp1 hp2
      obtain ⟨y, -, rfl⟩ := hp1
      obtain ⟨y', -, he⟩ := hp2
      simp only [Prod.mk.injEq] at he
      exact hxx' he.1.symm
  · intro j hj j' hj' hjj'
    simp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro p hp1 hp2
    simp only [Finset.mem_biUnion, Finset.mem_image] at hp1 hp2
    obtain ⟨x, hx, y, -, rfl⟩ := hp1
    obtain ⟨x', hx', y', -, he⟩ := hp2
    simp only [Prod.mk.injEq] at he
    obtain ⟨rfl, -⟩ := he
    have hpj := hp j (Finset.mem_range.mp hj)
    have hpj' := hp j' (Finset.mem_range.mp hj')
    obtain ⟨f1, f2, -⟩ := piece_facts hpj
    obtain ⟨f1', f2', -⟩ := piece_facts hpj'
    have m1 := (mem_xrange f1 f2).mp hx
    have m2 := (mem_xrange f1' f2').mp hx'
    have key : ∀ a b, a < b → b < D.lu.length → (D.piece a).mem q x' → (D.piece b).mem q x' → False := by
      intro a b hab hb ma mb
      obtain ⟨-, ma2⟩ := ma
      obtain ⟨mb1, -⟩ := mb
      have ma2' : x' * (D.piece a).zhd ≤ q * (D.piece a).zhn := by split_ifs at ma2 <;> linarith
      obtain ⟨hz, hd⟩ := z_le h (show a + 1 ≤ b by omega) (by omega)
      have hda := (piece_facts (hp a (by omega))).2.1
      simp only [PolyData.piece] at ma2' mb1 hda
      nlinarith
    rcases Nat.lt_or_gt_of_ne hjj' with hlt | hlt
    · exact key j j' hlt (Finset.mem_range.mp hj') m1 m2
    · exact key j' j hlt (Finset.mem_range.mp hj) m2 m1

end poly

end PolygonLines.FL
