import PolygonLines.Search3Tight
import PolygonLines.Search3Lists
import PolygonLines.Search3Farkas
import PolygonLines.Families
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex
import Mathlib.Data.List.GetD

/-!
# The invariant of the search

Fix `X` on the open simplex whose six values `cos (π (X_r / 4620 - 1/2))` are those of a member of a
family `(K, J)`. A search state is *consistent* (`Inv`) with `X`, the parameters `T` of the opened
blocks and the parameters `y` of the blocks of the member, when the assigned positions are those
not in the list `rs` of remaining positions, they agree with `X` and `T` (`SemB`), and the values
of the remaining positions are the remaining constants and block values (`mset`).
-/

namespace PolygonLines.S3

open PolygonLines

/-- The value of position `r`. -/
noncomputable def val (X : ℕ → ℝ) (r : ℕ) : ℝ := Real.cos (Real.pi * (X r / 4620 - 1 / 2))

/-- The value of slot `e` of a block with parameter `y`. -/
noncomputable def bval (y : ℝ) (e : ℕ) : ℝ := Real.cos (Real.pi * (y + 2 * (e : ℝ) / 2310))

/-- The values of the blocks. -/
noncomputable def blocksM (y : ℕ → ℝ) (rb : List (List ℕ)) : Multiset ℝ :=
  (rb.mapIdx (fun b (L : List ℕ) => ((L : Multiset ℕ).map (bval (y b))))).sum

/-- The remaining values of a state. -/
noncomputable def mset (st : St) (y : ℕ → ℝ) : Multiset ℝ :=
  ((st.remC : Multiset ℕ).map kval) + blocksM y st.rb

/-- The sign `(-1)^s`. -/
def sgn (s : ℕ) : ℝ := if s = 0 then 1 else -1

/-- The invariant. -/
structure Inv (J : List ℕ) (X T y : ℕ → ℝ) (rs : List ℕ) (st : St) : Prop where
  sem : SemB X T st.P st.B (omask st.opn)
  nodup : rs.Nodup
  lt6 : ∀ r ∈ rs, r < 6
  rem : ∀ r < 6, r ∈ rs ↔ pos st.P r = 0
  vals : ((rs.map (val X) : List ℝ) : Multiset ℝ) = mset st y
  lenb : st.rb.length = J.length
  leno : st.opn.length = J.length
  len3 : J.length ≤ 3
  blk : ∀ r < 6, pos st.P r % 4 = 2 → pb (pos st.P r) < J.length ∧ st.opn.getD (pb (pos st.P r)) 0 ≠ 0
  full : ∀ b < J.length, st.opn.getD b 0 = 0 → st.rb.getD b [] = PBl.getD (J.getD b 0) []
  opnd : ∀ b < J.length, st.opn.getD b 0 ≠ 0 →
    (∃ r0 < 6, T b = X r0) ∧ (st.opn.getD b 0 - 1) / 2 ≤ 1848 ∧
    ∃ m0 : ℤ, T b / 4620 - 1 / 2 =
      sgn ((st.opn.getD b 0 - 1) % 2) * (y b + 2 * (((st.opn.getD b 0 - 1) / 2 : ℕ) : ℝ) / 2310) + 2 * m0
  slots : ∀ b, ∀ e ∈ st.rb.getD b [], e ≤ 1848
  consts : ∀ k ∈ st.remC, k ≤ 2310

/-! ### Cosines -/

lemma cos_eq_cos_pi {a b : ℝ} (h : Real.cos (Real.pi * a) = Real.cos (Real.pi * b)) :
    ∃ s < 2, ∃ m : ℤ, b = sgn s * a + 2 * m := by
  rw [Real.cos_eq_cos_iff] at h
  obtain ⟨k, hk | hk⟩ := h
  · refine ⟨0, by norm_num, k, ?_⟩
    simp only [sgn, if_true, one_mul]
    have := Real.pi_pos
    have : Real.pi * b = Real.pi * (a + 2 * k) := by rw [hk]; ring
    have := mul_left_cancel₀ Real.pi_ne_zero this
    linarith
  · refine ⟨1, by norm_num, k, ?_⟩
    simp only [sgn, one_ne_zero, if_false]
    have : Real.pi * b = Real.pi * (-a + 2 * k) := by rw [hk]; ring
    have := mul_left_cancel₀ Real.pi_ne_zero this
    linarith

lemma cos_pi_add_two_mul (a : ℝ) (m : ℤ) : Real.cos (Real.pi * (a + 2 * m)) = Real.cos (Real.pi * a) := by
  rw [show Real.pi * (a + 2 * m) = Real.pi * a + (m : ℤ) * (2 * Real.pi) by ring]
  exact Real.cos_add_int_mul_two_pi _ _

lemma cos_pi_neg (a : ℝ) : Real.cos (Real.pi * -a) = Real.cos (Real.pi * a) := by
  rw [mul_neg, Real.cos_neg]

lemma cos_pi_sgn (s : ℕ) (a : ℝ) : Real.cos (Real.pi * (sgn s * a)) = Real.cos (Real.pi * a) := by
  unfold sgn; split_ifs
  · rw [one_mul]
  · rw [neg_one_mul, cos_pi_neg]

/-! ### Multisets -/

lemma mem_list_sum {α : Type*} {l : List (Multiset α)} {a : α} : a ∈ l.sum ↔ ∃ m ∈ l, a ∈ m := by
  induction l with
  | nil => simp
  | cons x l ih => simp [List.sum_cons, Multiset.mem_add, ih]

lemma map_erase_of_mem {α β : Type*} [DecidableEq α] [DecidableEq β] (f : α → β) {s : Multiset α}
    {a : α} (h : a ∈ s) : (s.map f).erase (f a) = (s.erase a).map f := by
  obtain ⟨t, rfl⟩ := Multiset.exists_cons_of_mem h
  simp

lemma sum_set_erase {α : Type*} [DecidableEq α] (l : List (Multiset α)) (i : ℕ) (hi : i < l.length)
    {a : α} (ha : a ∈ l[i]) : l.sum.erase a = (l.set i (l[i].erase a)).sum := by
  induction l generalizing i with
  | nil => simp at hi
  | cons x l ih =>
    cases i with
    | zero =>
      simp only [List.getElem_cons_zero] at ha
      simp [Multiset.erase_add_left_pos _ ha]
    | succ i =>
      simp only [List.length_cons, Nat.add_lt_add_iff_right] at hi
      simp only [List.getElem_cons_succ] at ha
      have hm : a ∈ l.sum := mem_list_sum.mpr ⟨_, List.getElem_mem hi, ha⟩
      simp [Multiset.erase_add_right_pos _ hm, ih i hi ha]

end PolygonLines.S3
