import PolygonLines.Count
import PolygonLines.Sines
import PolygonLines.Families

/-!
# Concurrency of a nested list, line by line

Lemma 6.2 of Paper I: the lines of a nested list `ℓ_0, …, ℓ_{j-1}` (`j ≥ 2`) have a common point if and
only if the outer two are not parallel and, for every `t`, the lines `ℓ_0, ℓ_1, ℓ_t` have a common
point (`concL_iff`). By `concurrent_iff_sin`, each of these is a condition on six sines.
-/

namespace PolygonLines

open Complex

/-- Two lines of the arrangement through different pairs of vertices are not parallel. -/
def NotPar (n x y x' y' : ℕ) : Prop := vertex n x * vertex n y ≠ vertex n x' * vertex n y'

theorem concL_iff {n j : ℕ} {u v : Fin j → ℕ} (h : Nested n j u v) (hj : 2 ≤ j) :
    ConcL n j u v ↔ NotPar n (u ⟨0, by omega⟩) (v ⟨0, by omega⟩) (u ⟨1, by omega⟩) (v ⟨1, by omega⟩) ∧
      ∀ t, ∃ z, z ∈ L n (u ⟨0, by omega⟩) (v ⟨0, by omega⟩) ∧ z ∈ L n (u ⟨1, by omega⟩) (v ⟨1, by omega⟩) ∧
        z ∈ L n (u t) (v t) := by
  set t0 : Fin j := ⟨0, by omega⟩
  set t1 : Fin j := ⟨1, by omega⟩
  have h01 : t0 < t1 := by simp [t0, t1, Fin.lt_def]
  have a1 := h.mono h01
  have a2 := h.anti h01
  have a3 := h.lt t1 t1
  have a4 := h.ltn t0
  have hu0 := h.zero t0 rfl
  have vi := fun a b (ha : a < n) (hb : b < n) (hab : a ≠ b) => vertex_injective ha hb hab
  have hne1 : ¬(vertex n (u t0) = vertex n (u t1) ∧ vertex n (v t0) = vertex n (v t1)) :=
    fun hh => absurd hh.1 (vi _ _ (by omega) (by omega) (by omega))
  have hne2 : ¬(vertex n (u t0) = vertex n (v t1) ∧ vertex n (v t0) = vertex n (u t1)) :=
    fun hh => absurd hh.1 (vi _ _ (by omega) (by omega) (by omega))
  have l0 := vi (u t0) (v t0) (by omega) a4 (by omega)
  have l1 := vi (u t1) (v t1) (by omega) (by omega) (by omega)
  constructor
  · rintro ⟨z, hz⟩
    refine ⟨(exists_mem_inter_iff (norm_vertex _) (norm_vertex _) (norm_vertex _) (norm_vertex _)
      l0 l1 hne1 hne2).mp ⟨z, hz t0, hz t1⟩, fun t => ⟨z, hz t0, hz t1, hz t⟩⟩
  · rintro ⟨hpar, hz⟩
    obtain ⟨z, hz0, hz1, -⟩ := hz t0
    refine ⟨z, fun t => ?_⟩
    obtain ⟨z', h0', h1', ht'⟩ := hz t
    have := eq_of_mem_inter (norm_vertex _) (norm_vertex _) (norm_vertex _) (norm_vertex _) l0 l1
      hpar hz0 hz1 h0' h1'
    rw [this]
    exact ht'

/-- **Three lines and the 118 families.** For vertex pairs `i₁, j₁`, `i₂, j₂`, `i₃, j₃` (each pair
distinct, the first two lines not parallel), the three lines have a common point if and only if the
six values `sin (π m_r / n) = cos (π (m_r / n - 1/2))` are those of a member of one of the 118
families. -/
theorem concurrent_iff_family {n i₁ j₁ i₂ j₂ i₃ j₃ : ℕ} (h₁ : vertex n i₁ ≠ vertex n j₁)
    (h₂ : vertex n i₂ ≠ vertex n j₂) (h₃ : vertex n i₃ ≠ vertex n j₃)
    (hpar : vertex n i₁ * vertex n j₁ ≠ vertex n i₂ * vertex n j₂) :
    (∃ z, z ∈ lineThrough (vertex n i₁) (vertex n j₁) ∧ z ∈ lineThrough (vertex n i₂) (vertex n j₂) ∧
        z ∈ lineThrough (vertex n i₃) (vertex n j₃)) ↔
      ∃ F ∈ families, InFamily F (Finset.univ.val.map fun r =>
        Real.sin (Real.pi * (mVec i₁ j₁ i₂ j₂ i₃ j₃ r : ℝ) / n)) := by
  rw [concurrent_iff_sin h₁ h₂ h₃ hpar]
  set α : Fin 6 → ℚ := fun r => (mVec i₁ j₁ i₂ j₂ i₃ j₃ r : ℚ) / n - 1 / 2 with hα
  have hcos : ∀ r, Real.cos (Real.pi * (α r : ℝ)) =
      Real.sin (Real.pi * (mVec i₁ j₁ i₂ j₂ i₃ j₃ r : ℝ) / n) := by
    intro r
    rw [hα]
    push_cast
    rw [show Real.pi * ((mVec i₁ j₁ i₂ j₂ i₃ j₃ r : ℝ) / n - 1 / 2) =
      Real.pi * (mVec i₁ j₁ i₂ j₂ i₃ j₃ r : ℝ) / n - Real.pi / 2 by ring, Real.cos_sub_pi_div_two]
  have := cos_sum_eq_zero_iff α
  simp only [hcos] at this
  exact this

end PolygonLines
