import ElementaryCountCore

/-! Final arithmetic of the two formulas in §8. -/

namespace ElementaryCountCore

def Coefficient.scale (c : Coefficient) (w : ℤ) : Coefficient :=
  ⟨c.divisor,w*c.constant,w*c.linear,w*c.quadratic⟩

theorem coefficient_value_scale (c : Coefficient) (w n : ℤ) :
    coefficientValue (c.scale w) n = w*coefficientValue c n := by
  unfold coefficientValue Coefficient.scale
  split_ifs <;> ring

theorem targetSum_append (a b : List Coefficient) (n : ℤ) :
    targetSum (a++b) n = targetSum a n + targetSum b n := by
  simp [targetSum]

theorem targetSum_scale (rows : List Coefficient) (w n : ℤ) :
    targetSum (rows.map (fun c => c.scale w)) n = w*targetSum rows n := by
  induction rows with
  | nil => simp [targetSum]
  | cons c cs ih =>
    change coefficientValue (c.scale w) n +
      targetSum (cs.map (fun c => c.scale w)) n =
      w*(coefficientValue c n + targetSum cs n)
    rw [coefficient_value_scale,ih]
    ring

theorem targetSum_perm {rows more : List Coefficient} (h : rows.Perm more) (n : ℤ) :
    targetSum rows n = targetSum more n :=
  (h.map (fun c => coefficientValue c n)).sum_eq

structure CoefficientGroup where
  divisor : ℤ
  rows : List Coefficient
  deriving DecidableEq, Repr

def mergeRows (d : ℤ) (rows : List Coefficient) : Coefficient :=
  ⟨d,(rows.map (·.constant)).sum,(rows.map (·.linear)).sum,(rows.map (·.quadratic)).sum⟩

def CoefficientGroup.merged (g : CoefficientGroup) : Coefficient := mergeRows g.divisor g.rows

theorem merge_rows_sound (d n : ℤ) (rows : List Coefficient)
    (hd : ∀ c ∈ rows, c.divisor = d) :
    targetSum rows n = coefficientValue (mergeRows d rows) n := by
  induction rows with
  | nil => simp [targetSum,mergeRows,coefficientValue]
  | cons c cs ih =>
    have hc := hd c (by simp)
    have hl : ∀ x ∈ cs, x.divisor = d :=
      fun x hx => hd x (List.mem_cons_of_mem _ hx)
    change coefficientValue c n + targetSum cs n =
      coefficientValue (mergeRows d (c::cs)) n
    rw [ih hl]
    simp only [coefficientValue,mergeRows,List.map_cons,List.sum_cons,hc]
    by_cases hz : n%d=0 <;> simp [hz] <;> ring

theorem target_group_sound (groups : List CoefficientGroup) (n : ℤ)
    (h : ∀ g ∈ groups, ∀ c ∈ g.rows, c.divisor = g.divisor) :
    targetSum (groups.flatMap CoefficientGroup.rows) n =
      targetSum (groups.map CoefficientGroup.merged) n := by
  induction groups with
  | nil => rfl
  | cons g gs ih =>
    rw [List.flatMap_cons,targetSum_append,
      merge_rows_sound _ _ _ (h g (by simp))]
    change coefficientValue g.merged n + targetSum (gs.flatMap CoefficientGroup.rows) n =
      coefficientValue g.merged n + targetSum (gs.map CoefficientGroup.merged) n
    rw [ih (fun g hg => h g (List.mem_cons_of_mem _ hg))]

def delta (d n : ℤ) : ℚ := if n%d=0 then 1 else 0

theorem cast_coefficient_value (c : Coefficient) (n : ℤ) :
    (coefficientValue c n : ℚ) =
      delta c.divisor n * ((c.constant:ℚ)+c.linear*(n:ℚ)+c.quadratic*(n:ℚ)^2) := by
  unfold coefficientValue delta
  split_ifs <;> push_cast <;> ring

theorem cast_targetSum (rows : List Coefficient) (n : ℤ) :
    (targetSum rows n : ℚ) =
      (rows.map fun c => delta c.divisor n *
        ((c.constant:ℚ)+c.linear*(n:ℚ)+c.quadratic*(n:ℚ)^2)).sum := by
  induction rows with
  | nil => simp [targetSum]
  | cons c cs ih =>
    change (↑(coefficientValue c n + targetSum cs n) : ℚ) = _
    rw [Int.cast_add,cast_coefficient_value,ih]
    rfl

#print axioms target_group_sound

end ElementaryCountCore
