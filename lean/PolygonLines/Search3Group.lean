import PolygonLines.Search3Inv

/-!
# The blocks `R_2`, `R_3`, `R_5` are groups

The offsets of the blocks `R_2`, `R_3`, `R_5` form subgroups of `ℤ/2310`. So the values of such a
block do not change when its parameter `y` is replaced by `± (y + 2e/2310)` for an offset `e`
(`blockVals_shift`). This lets the search open these blocks with the first slot `0` and the sign `+`.
-/

namespace PolygonLines.S3

open PolygonLines

/-- The offset that `e'` becomes after the change of parameter `y ↦ (-1)^s (y + 2e/2310)`. -/
def shiftE (e s e' : ℕ) : ℕ := (e + (if s = 0 then e' else 2310 - e')) % 2310

lemma bval_shift (y : ℝ) {e s e' : ℕ} (hs : s < 2) (he' : e' ≤ 2310) :
    bval (sgn s * (y + 2 * (e : ℝ) / 2310)) e' = bval y (shiftE e s e') := by
  unfold bval shiftE
  set z := e + (if s = 0 then e' else 2310 - e') with hz
  have hq := Nat.div_add_mod z 2310
  set q := z / 2310
  set g := z % 2310
  have hzr : (z : ℝ) = 2310 * q + g := by exact_mod_cast hq.symm
  interval_cases s
  · simp only [sgn, if_true, one_mul] at hz ⊢
    have : y + 2 * (e : ℝ) / 2310 + 2 * (e' : ℝ) / 2310 = (y + 2 * (g : ℝ) / 2310) + 2 * ((q : ℤ) : ℝ) := by
      have : (z : ℝ) = e + e' := by rw [hz]; push_cast; ring
      push_cast
      field_simp
      linarith
    rw [this, cos_pi_add_two_mul]
  · simp only [sgn, one_ne_zero, if_false] at hz ⊢
    have : -1 * (y + 2 * (e : ℝ) / 2310) + 2 * (e' : ℝ) / 2310 =
        -((y + 2 * (g : ℝ) / 2310) + 2 * (((q : ℤ) - 1 : ℤ) : ℝ)) := by
      have : (z : ℝ) = e + 2310 - e' := by rw [hz, Nat.cast_add, Nat.cast_sub he']; push_cast; ring
      push_cast
      field_simp
      linarith
    rw [this, cos_pi_neg, cos_pi_add_two_mul]

/-- The shifts permute the offsets of the group blocks (checked by the kernel). -/
theorem shift_perm : ∀ j < 3, ∀ e ∈ PBl.getD j [], ∀ s < 2,
    ((PBl.getD j []).map (shiftE e s)).Perm (PBl.getD j []) := by
  decide

lemma PBl_le : ∀ j, ∀ e ∈ PBl.getD j [], e ≤ 1848 := by
  intro j e he
  rcases j with _ | _ | _ | _ | j <;> simp [PBl] at he <;> omega

lemma zero_mem_PBl : ∀ j < 4, 0 ∈ PBl.getD j [] := by decide

theorem blockVals_shift {j : ℕ} (hj : j < 3) {e s : ℕ} (he : e ∈ PBl.getD j []) (hs : s < 2) (y : ℝ) :
    (((PBl.getD j []).map (bval (sgn s * (y + 2 * (e : ℝ) / 2310))) : List ℝ) : Multiset ℝ) =
      (((PBl.getD j []).map (bval y) : List ℝ) : Multiset ℝ) := by
  have h1 : (PBl.getD j []).map (bval (sgn s * (y + 2 * (e : ℝ) / 2310))) =
      ((PBl.getD j []).map (shiftE e s)).map (bval y) := by
    rw [List.map_map]
    apply List.map_congr_left
    intro e' he'
    exact bval_shift y hs (by have := PBl_le j e' he'; omega)
  rw [h1]
  exact Multiset.coe_eq_coe.mpr ((shift_perm j hj e he s hs).map _)

end PolygonLines.S3
