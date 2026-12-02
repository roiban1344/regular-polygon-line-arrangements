import PolygonLines.Search3Thm

/-!
# The pieces as systems of linear equations

A leaf `P` of the search describes the set of `X` with `X_r = c_r + s_r T_{b_r}` for some parameters
`T`. Eliminating the parameters gives linear equations with integer coefficients (`leafEqs`): a
constant position is `X_r = c_r`, and a later position `r` of a block with first position `r₀` is
`s_r X_r - s_{r₀} X_{r₀} = s_r c_r - s_{r₀} c_{r₀}` (`exists_T_iff`).
-/

namespace PolygonLines.S3

open PolygonLines

/-- `Σ_{r<6} a_r X_r`. -/
noncomputable def dot6 (a : List ℤ) (X : ℕ → ℝ) : ℝ := ∑ r ∈ Finset.range 6, (a.getD r 0 : ℝ) * X r

/-- The first position of block `b` (a position with `s_r ≠ 0` and `b_r = b`). -/
def firstIn (P b : ℕ) : Option ℕ := (List.range 6).find? (fun r => leafS P r != 0 && leafB P r == b)

/-- The unit vector `e_r` of length 6. -/
def unit6 (r : ℕ) : List ℤ := (List.range 6).map (fun i => if i = r then 1 else 0)

/-- The equation of position `r` (none for the first position of a block). -/
def leafEq (P r : ℕ) : Option (List ℤ × ℤ) :=
  if leafS P r = 0 then some (unit6 r, leafC P r)
  else match firstIn P (leafB P r) with
    | some r0 => if r0 = r then none else
        some ((List.range 6).map (fun i => leafS P r * (if i = r then 1 else 0) -
          leafS P r0 * (if i = r0 then 1 else 0)), leafS P r * leafC P r - leafS P r0 * leafC P r0)
    | none => none

/-- The equations of a leaf. -/
def leafEqs (P : ℕ) : List (List ℤ × ℤ) := (List.range 6).filterMap (leafEq P)

lemma leafS_cases (P r : ℕ) : leafS P r = 0 ∨ leafS P r = 1 ∨ leafS P r = -1 := by
  unfold leafS; simp only [nbeq, nmod, cond_eq_ite]; split_ifs <;> simp

lemma dot6_eq {f : ℕ → ℤ} (a : List ℤ) (X : ℕ → ℝ) (ha : a = (List.range 6).map (fun i => f i)) :
    dot6 a X = ∑ r ∈ Finset.range 6, (f r : ℝ) * X r := by
  unfold dot6
  apply Finset.sum_congr rfl
  intro r hr
  rw [ha, List.getD_eq_getElem _ _ (by simpa using Finset.mem_range.mp hr)]
  simp

lemma sum_ite_eq6 (r : ℕ) (hr : r < 6) (X : ℕ → ℝ) :
    ∑ i ∈ Finset.range 6, ((if i = r then (1 : ℤ) else 0 : ℤ) : ℝ) * X i = X r := by
  rw [Finset.sum_eq_single r]
  · simp
  · intro i _ hi; simp [hi]
  · intro h; exact absurd (Finset.mem_range.mpr hr) h

lemma firstIn_spec {P b r0 : ℕ} (h : firstIn P b = some r0) :
    r0 < 6 ∧ leafS P r0 ≠ 0 ∧ leafB P r0 = b := by
  unfold firstIn at h
  have h1 := List.find?_some h
  have h2 := List.mem_of_find?_eq_some h
  simp only [bne_iff_ne, ne_eq, Bool.and_eq_true, beq_iff_eq] at h1
  exact ⟨List.mem_range.mp h2, h1.1, h1.2⟩

lemma firstIn_isSome {P r : ℕ} (hr : r < 6) (hs : leafS P r ≠ 0) : ∃ r0, firstIn P (leafB P r) = some r0 := by
  unfold firstIn
  cases h : (List.range 6).find? (fun i => leafS P i != 0 && leafB P i == leafB P r) with
  | some r0 => exact ⟨r0, rfl⟩
  | none =>
    have := List.find?_eq_none.mp h r (List.mem_range.mpr hr)
    simp [hs] at this

lemma sq_leafS {P r : ℕ} (h : leafS P r ≠ 0) : (leafS P r : ℝ) * leafS P r = 1 := by
  rcases leafS_cases P r with h0 | h1 | h1
  · exact absurd h0 h
  · rw [h1]; norm_num
  · rw [h1]; norm_num

/-- The parameters recovered from `X`. -/
noncomputable def Tof (P : ℕ) (X : ℕ → ℝ) (b : ℕ) : ℝ :=
  match firstIn P b with
  | some r0 => leafS P r0 * (X r0 - leafC P r0)
  | none => 0

lemma mem_leafEqs {P : ℕ} {e : List ℤ × ℤ} : e ∈ leafEqs P ↔ ∃ r < 6, leafEq P r = some e := by
  unfold leafEqs; simp [List.mem_filterMap]

/-- **Eliminating the parameters.** -/
theorem exists_T_iff (P : ℕ) (X : ℕ → ℝ) :
    (∃ T : ℕ → ℝ, ∀ r < 6, X r = leafC P r + leafS P r * T (leafB P r)) ↔
      ∀ e ∈ leafEqs P, dot6 e.1 X = e.2 := by
  constructor
  · rintro ⟨T, hT⟩ e he
    obtain ⟨r, hr, he⟩ := mem_leafEqs.mp he
    unfold leafEq at he
    split_ifs at he with hs
    · cases he
      dsimp only [unit6]
      rw [dot6_eq (f := fun i => if i = r then 1 else 0) _ X rfl]
      beta_reduce
      rw [sum_ite_eq6 r hr, hT r hr, hs]; simp
    · obtain ⟨r0, hr0⟩ := firstIn_isSome hr hs
      rw [hr0] at he
      obtain ⟨h0, hs0, hb0⟩ := firstIn_spec hr0
      simp only at he
      split_ifs at he with hrr
      cases he
      rw [dot6_eq _ X rfl]
      simp only [Int.cast_sub, Int.cast_mul, sub_mul, Finset.sum_sub_distrib, mul_assoc,
        ← Finset.mul_sum]
      rw [sum_ite_eq6 r hr, sum_ite_eq6 r0 h0, hT r hr, hT r0 h0, hb0]
      have e1 := sq_leafS hs
      have e2 := sq_leafS hs0
      push_cast
      linear_combination (T (leafB P r)) * e1 - (T (leafB P r)) * e2
  · intro h
    refine ⟨Tof P X, fun r hr => ?_⟩
    by_cases hs : leafS P r = 0
    · have := h (unit6 r, leafC P r) (mem_leafEqs.mpr ⟨r, hr, by simp [leafEq, hs]⟩)
      dsimp only [unit6] at this
      rw [dot6_eq (f := fun i => if i = r then 1 else 0) _ X rfl] at this
      beta_reduce at this
      rw [sum_ite_eq6 r hr] at this
      rw [hs, this]; simp
    · obtain ⟨r0, hr0⟩ := firstIn_isSome hr hs
      obtain ⟨h0, hs0, hb0⟩ := firstIn_spec hr0
      have e1 := sq_leafS hs
      have e2 := sq_leafS hs0
      unfold Tof
      rw [hr0]
      by_cases hrr : r0 = r
      · subst hrr
        linear_combination -(X r0 - leafC P r0) * e1
      · have hle : leafEq P r = some ((List.range 6).map (fun i => (leafS P r * if i = r then 1 else 0) -
            leafS P r0 * if i = r0 then 1 else 0), leafS P r * leafC P r - leafS P r0 * leafC P r0) := by
          simp only [leafEq, if_neg hs, hr0, if_neg hrr]
        have := h _ (mem_leafEqs.mpr ⟨r, hr, hle⟩)
        rw [dot6_eq _ X rfl] at this
        simp only [Int.cast_sub, Int.cast_mul, sub_mul, Finset.sum_sub_distrib, mul_assoc,
          ← Finset.mul_sum] at this
        rw [sum_ite_eq6 r hr, sum_ite_eq6 r0 h0] at this
        push_cast at this
        linear_combination (leafS P r : ℝ) * this - (X r - leafC P r) * e1

end PolygonLines.S3
