import PolygonLines.Search3Bridge
import PolygonLines.Search3Sem
import PolygonLines.Search3Families
import PolygonLines.S3Data.Conv

/-!
# The pieces of three lines

**Theorem** (`concurrent_iff_piece`). For a nested triple of lines
`(0, v₀), (u₁, v₁), (u₂, v₂)` with `0 < u₁ < u₂ < v₂ < v₁ < v₀ < n` whose outer two lines are not
parallel, the three lines have a common point if and only if the six numbers `X_r = 4620 m_r / n`
lie on one of the pieces `X_r = c_r + s_r T_{b_r}` kept by the search (`keptAll`).
-/

namespace PolygonLines.S3

open PolygonLines

lemma families_facts : ∀ F ∈ families, (∀ j ∈ F.2, j < 4) ∧ F.2.length ≤ 3 ∧ (∀ k ∈ F.1, k ≤ 2310) := by
  decide

lemma forallL_mem {α : Type} {p : α → Prop} : ∀ {l : List α}, ForallL p l → ∀ x ∈ l, p x
  | [], _, x, hx => by simp at hx
  | a :: l, ⟨h1, h2⟩, x, hx => by
    rcases List.mem_cons.mp hx with rfl | hx
    · exact h1
    · exact forallL_mem h2 x hx

lemma keptAll_fst : keptAll.map Prod.fst = families := rfl

/-- `X` lies on a kept piece. -/
def OnPiece (X : ℕ → ℝ) : Prop := ∃ x ∈ keptAll, ∃ P ∈ x.2, ∃ T : ℕ → ℝ, ∀ r < 6, X r = leafX P T r

lemma val_order_perm (X : ℕ → ℝ) :
    (([0, 3, 1, 2, 4, 5].map (val X) : List ℝ) : Multiset ℝ) = (((List.range 6).map (val X) : List ℝ) : Multiset ℝ) :=
  Multiset.coe_eq_coe.mpr ((show ([0, 3, 1, 2, 4, 5] : List ℕ).Perm (List.range 6) by decide).map _)

/-- **Members of the families lie on kept pieces.** -/
theorem onPiece_of_family {X : ℕ → ℝ} (hX : InSimp X) {F : List ℕ × List ℕ} (hF : F ∈ families)
    (h : InFamily F (((List.range 6).map (val X) : List ℝ) : Multiset ℝ)) : OnPiece X := by
  obtain ⟨hJ, hJ3, hK⟩ := families_facts F hF
  obtain ⟨Q, hQ, hC⟩ := h
  obtain ⟨y, hy⟩ := famVals_eq_blocksM (K := F.1) hQ
  have hI : Inv F.2 X (fun _ => 0) y [0, 3, 1, 2, 4, 5] (init F.1 F.2) :=
    inv_init _ y hJ3 hK (by rw [val_order_perm, hC, hy])
  rw [← keptAll_fst] at hF
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hF
  have hcov := forallL_mem cov_all x hx
  obtain ⟨P, hP, T, hT⟩ := exists_kept hX hJ hcov hI
  exact ⟨x, hx, P, hP, T, fun r hr => (hT r hr).1⟩

/-- **Kept pieces consist of members of the families.** -/
theorem family_of_onPiece {X : ℕ → ℝ} (h : OnPiece X) :
    ∃ F ∈ families, InFamily F (((List.range 6).map (val X) : List ℝ) : Multiset ℝ) := by
  obtain ⟨x, hx, P, hP, T, hT⟩ := h
  obtain ⟨cs, hcs⟩ := forallL_mem conv_all x hx
  have hF : x.1 ∈ families := by rw [← keptAll_fst]; exact List.mem_map_of_mem hx
  obtain ⟨-, -, hK⟩ := families_facts _ hF
  obtain ⟨c, hc⟩ := convAll_spec hcs P hP
  refine ⟨x.1, hF, ?_⟩
  have := conv_sound (fun k hk => by have := hK k hk; omega) hc T
  have e : (List.range 6).map (val X) = (List.range 6).map (val (leafX P T)) := by
    apply List.map_congr_left
    intro r hr
    unfold val
    rw [hT r (List.mem_range.mp hr)]
  rw [e]
  exact this

/-- **The pieces of three lines.** For a nested triple `(0, v₀), (u₁, v₁), (u₂, v₂)`,
`0 < u₁ < u₂ < v₂ < v₁ < v₀ < n`, whose outer two lines are not parallel (`u₁ + v₁ ≠ v₀`), the three
lines have a common point if and only if `X_r = 4620 m_r / n` lies on a kept piece. -/
theorem concurrent_iff_piece {n u₁ v₁ u₂ v₂ v₀ : ℕ} (h1 : 0 < u₁) (h2 : u₁ < u₂) (h3 : u₂ < v₂)
    (h4 : v₂ < v₁) (h5 : v₁ < v₀) (h6 : v₀ < n) (hpar : u₁ + v₁ ≠ v₀) :
    (∃ z, z ∈ lineThrough (vertex n 0) (vertex n v₀) ∧ z ∈ lineThrough (vertex n u₁) (vertex n v₁) ∧
        z ∈ lineThrough (vertex n u₂) (vertex n v₂)) ↔ OnPiece (Xof n 0 v₀ u₁ v₁ u₂ v₂) := by
  have hn : 0 < n := by omega
  have hX := inSimp_of_nested h1 h2 h3 h4 h5 h6
  have hp : vertex n 0 * vertex n v₀ ≠ vertex n u₁ * vertex n v₁ := by
    rw [← vertex_add_mod hn, ← vertex_add_mod hn]
    apply vertex_injective (Nat.mod_lt _ hn) (Nat.mod_lt _ hn)
    rw [zero_add, Nat.mod_eq_of_lt h6]
    rcases Nat.lt_or_ge (u₁ + v₁) n with k | k
    · rw [Nat.mod_eq_of_lt k]; omega
    · rw [Nat.mod_eq_sub_mod k, Nat.mod_eq_of_lt (by omega)]; omega
  rw [concurrent_iff_family (vertex_injective (by omega) h6 (by omega))
    (vertex_injective (by omega) (by omega) (by omega)) (vertex_injective (by omega) (by omega) (by omega)) hp,
    univ_map_sin hn]
  constructor
  · rintro ⟨F, hF, h⟩; exact onPiece_of_family hX hF h
  · intro h; exact family_of_onPiece h

end PolygonLines.S3
