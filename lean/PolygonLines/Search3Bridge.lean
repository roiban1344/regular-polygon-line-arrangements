import PolygonLines.Search3Main
import PolygonLines.Search3Conv

/-!
# From a member of a family to the search

The parameters of a member of a family can be listed in the order of the blocks of the family
(`exists_zip`), which turns `InFamily` into the multiset equation of the initial state of the
search (`famVals_eq_blocksM`).
-/

namespace PolygonLines.S3

open PolygonLines

lemma zip_perm {α β : Type*} {l₁ l₂ : List α} (h : l₁.Perm l₂) :
    ∀ zs : List β, zs.length = l₁.length → ∃ zs' : List β, zs'.length = l₂.length ∧
      (l₁.zip zs).Perm (l₂.zip zs') := by
  induction h with
  | nil => intro zs h; exact ⟨[], rfl, by simp⟩
  | cons x _ ih =>
    intro zs hz
    match zs, hz with
    | z :: zs, hz =>
      obtain ⟨zs', h1, h2⟩ := ih zs (by simpa using hz)
      exact ⟨z :: zs', by simp [h1], by simpa using h2⟩
  | swap x y l =>
    intro zs hz
    match zs, hz with
    | a :: b :: zs, hz' => exact ⟨b :: a :: zs, by simpa using hz', by simp [List.Perm.swap]⟩
  | trans _ _ ih1 ih2 =>
    intro zs hz
    obtain ⟨zs1, h1, h2⟩ := ih1 zs hz
    obtain ⟨zs2, h3, h4⟩ := ih2 zs1 h1
    exact ⟨zs2, h3, h2.trans h4⟩

lemma exists_zip {β : Type*} : ∀ (Q : List (ℕ × β)) (J : List ℕ), (Q.map Prod.fst).Perm J →
    ∃ ys : List β, ys.length = J.length ∧ Q.Perm (J.zip ys)
  | [], J, h => by
    have hJ : J = [] := List.perm_nil.mp (by simpa using h.symm)
    subst hJ
    exact ⟨[], rfl, by simp⟩
  | (j, w) :: Q, J, h => by
    have hj : j ∈ J := h.subset (by simp)
    have hJ : J.Perm (j :: J.erase j) := List.perm_cons_erase hj
    have h' : (Q.map Prod.fst).Perm (J.erase j) := by
      have := h.trans hJ
      simpa using this
    obtain ⟨ys, h1, h2⟩ := exists_zip Q (J.erase j) h'
    obtain ⟨zs, h3, h4⟩ := zip_perm hJ.symm (w :: ys) (by simp [h1])
    exact ⟨zs, h3, (h2.cons (j, w)).trans (by simpa using h4)⟩

lemma blocksM_map (y : ℕ → ℝ) (J : List ℕ) :
    blocksM y (J.map (fun j => getL PBl j)) =
      ((List.range J.length).map (fun b => blockVals (J.getD b 0) (y b))).sum := by
  unfold blocksM blockVals
  congr 1
  apply List.ext_getElem (by simp)
  intro i h1 h2
  have hi : i < J.length := by simpa using h2
  simp only [List.getElem_mapIdx, List.getElem_map, List.getElem_range, getL_eq, PBl_eq,
    Multiset.map_coe]
  rw [List.getD_eq_getElem J 0 hi]
  rfl

theorem famVals_eq_blocksM {K J : List ℕ} {Q : List (ℕ × ℝ)} (h : (Q.map Prod.fst).Perm J) :
    ∃ y : ℕ → ℝ, famVals (K, J) Q = ((K : Multiset ℕ).map kval) + blocksM y (J.map (fun j => getL PBl j)) := by
  obtain ⟨ys, h1, h2⟩ := exists_zip Q J h
  refine ⟨fun b => ys.getD b 0, ?_⟩
  unfold famVals
  congr 1
  rw [blocksM_map, (h2.map _).sum_eq]
  congr 1
  apply List.ext_getElem (by simp [h1])
  intro i hi1 hi2
  simp only [List.getElem_map, List.getElem_zip, List.getElem_range]
  rw [List.getD_eq_getElem _ _ (by simpa using hi2), List.getD_eq_getElem _ _ (by simp at hi1; omega)]

end PolygonLines.S3
