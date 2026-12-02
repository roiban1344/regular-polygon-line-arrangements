import PolygonLines.Count3
import PolygonLines.Union

/-!
# The concurrent nested triples as a union of flats

The equations of a kept leaf, multiplied by `n`, are integer rows in the positions
`p = (u₁, u₂, v₂, v₁, v₀)` (`rowsOfLeaf`). So the concurrent nested triples are the points of the open
simplex on the union of the flats `U3` and off the hyperplane `H : p₀ + p₃ = p₄` (`conc3_iff`).
-/

namespace PolygonLines.S3

open PolygonLines FL

/-- The coefficients of `m_r` in the positions. -/
def MProw : ℕ → List ℤ
  | 0 => [-1, 1, 1, -1, -1]
  | 1 => [-1, 1, 1, -1, 1]
  | 2 => [1, -1, -1, -1, 1]
  | 3 => [-1, -1, -1, 1, 1]
  | 4 => [1, 1, -1, 1, -1]
  | _ => [1, -1, 1, 1, -1]

/-- The row of an equation `Σ a_r X_r = κ` of a leaf, multiplied by `n`. -/
def rowOfEq (e : List ℤ × ℤ) : List ℤ :=
  (List.range 5).map (fun i => 4620 * ((List.range 6).map (fun r => e.1.getD r 0 * (MProw r).getD i 0)).sum) ++
    [-e.2]

/-- The rows of a leaf. -/
def rowsOfLeaf (P : ℕ) : List (List ℤ) := (leafEqs P).map rowOfEq

/-- The flats of the kept leaves, in the order of `keptAll`. -/
def U3 : List (List (List ℤ)) := (keptAll.flatMap (·.2)).map rowsOfLeaf

/-- The hyperplane of parallel outer lines. -/
def Hrow3 : List ℤ := [1, 0, 0, 1, -1, 0]

lemma mP_eq (p : Fin 5 → ℤ) (r : ℕ) : mP p r = ∑ i : Fin 5, (MProw r).getD i 0 * p i := by
  rcases r with _ | _ | _ | _ | _ | r <;> simp [mP, MProw, Fin.sum_univ_five] <;> ring

lemma rowOK_iff (e : List ℤ × ℤ) (p : Fin 5 → ℤ) (n : ℕ) :
    RowOK e p n ↔ dot (rowOfEq e) (FL.pn p n) = 0 := by
  unfold RowOK rowOfEq FL.pn
  rw [dot_append _ _ _ _ (by simp)]
  simp only [dot, add_zero, mul_neg]
  rw [dot_ofFn _ (by simp)]
  have e1 : ∑ r ∈ Finset.range 6, e.1.getD r 0 * (4620 * mP p r) =
      ∑ k : Fin 5, ((List.range 5).map (fun i => 4620 * ((List.range 6).map
        (fun r => e.1.getD r 0 * (MProw r).getD i 0)).sum)).getD k 0 * p k := by
    simp only [mP_eq, Finset.mul_sum, Finset.sum_range_succ, Finset.sum_range_zero, Fin.sum_univ_five,
      List.range_succ, List.range_zero, List.map, List.sum_cons, List.sum_nil]
    simp [List.getD_eq_getElem?_getD]
    ring
  rw [e1]
  constructor <;> intro h <;> linarith

lemma onLeafP_iff (P : ℕ) (p : Fin 5 → ℤ) (n : ℕ) : OnLeafP P p n ↔ OnFlat (rowsOfLeaf P) n p := by
  unfold OnLeafP OnFlat rowsOfLeaf
  simp only [List.mem_map, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]
  exact forall₂_congr (fun e _ => rowOK_iff e p n)

/-- **The concurrent nested triples are the points of the union off `H`.** -/
theorem conc3_iff (n : ℕ) (p : Fin 5 → ℤ) :
    Conc3 n p ↔ (∃ F ∈ U3, OnFlat F n p) ∧ ¬ OnFlat [Hrow3] n p := by
  unfold Conc3
  have hH : OnFlat [Hrow3] n p ↔ p 0 + p 3 = p 4 := by
    simp only [OnFlat, List.mem_singleton, forall_eq, Hrow3, FL.pn]
    simp [dot, List.ofFn_succ, Fin.succ]
    constructor <;> intro h <;> linarith
  rw [hH]
  constructor
  · rintro ⟨h1, x, hx, P, hP, h2⟩
    refine ⟨⟨rowsOfLeaf P, ?_, (onLeafP_iff P p n).mp h2⟩, h1⟩
    unfold U3
    exact List.mem_map_of_mem (List.mem_flatMap.mpr ⟨x, hx, hP⟩)
  · rintro ⟨⟨F, hF, h2⟩, h1⟩
    unfold U3 at hF
    obtain ⟨P, hP, rfl⟩ := List.mem_map.mp hF
    obtain ⟨x, hx, hP'⟩ := List.mem_flatMap.mp hP
    exact ⟨h1, x, hx, P, hP', (onLeafP_iff P p n).mpr h2⟩

end PolygonLines.S3
