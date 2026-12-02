import PolygonLines.Concurrent
import PolygonLines.Search3Inv

/-!
# The meaning of the search for the pieces of three lines

For a nested triple of lines `0 = u₀ < u₁ < u₂ < v₂ < v₁ < v₀ < n`, the scaled numbers
`X_r = 4620 m_r / n` satisfy six strict linear inequalities and `∑ X_r = 0` (`inSimp_of_nested`):
the inequalities say that the six arcs `g_1, …, g_6` are positive.
-/

namespace PolygonLines.S3

open PolygonLines

/-- `X_r = 4620 m_r / n` for the triple `(u₀, v₀), (u₁, v₁), (u₂, v₂)`. -/
noncomputable def Xof (n u₀ v₀ u₁ v₁ u₂ v₂ : ℕ) (r : ℕ) : ℝ :=
  4620 * (mVec u₀ v₀ u₁ v₁ u₂ v₂ ⟨r % 6, Nat.mod_lt _ (by norm_num)⟩ : ℝ) / n

theorem inSimp_of_nested {n u₁ v₁ u₂ v₂ v₀ : ℕ} (h1 : 0 < u₁) (h2 : u₁ < u₂) (h3 : u₂ < v₂)
    (h4 : v₂ < v₁) (h5 : v₁ < v₀) (h6 : v₀ < n) : InSimp (Xof n 0 v₀ u₁ v₁ u₂ v₂) := by
  have hn : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have c1 : (0 : ℝ) < u₁ := by exact_mod_cast h1
  have c2 : (u₁ : ℝ) < u₂ := by exact_mod_cast h2
  have c3 : (u₂ : ℝ) < v₂ := by exact_mod_cast h3
  have c4 : (v₂ : ℝ) < v₁ := by exact_mod_cast h4
  have c5 : (v₁ : ℝ) < v₀ := by exact_mod_cast h5
  have c6 : (v₀ : ℝ) < n := by exact_mod_cast h6
  simp only [InSimp, Xof, mVec]
  norm_num
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals first
    | (rw [← sub_pos]; field_simp; push_cast; nlinarith)
    | (field_simp; ring)

/-- The values `sin (π m_r / n)` are the values `cos (π (X_r / 4620 - 1/2))`. -/
lemma univ_map_sin {n : ℕ} (hn : 0 < n) (u₀ v₀ u₁ v₁ u₂ v₂ : ℕ) :
    (Finset.univ.val.map fun r : Fin 6 => Real.sin (Real.pi * (mVec u₀ v₀ u₁ v₁ u₂ v₂ r : ℝ) / n)) =
      (((List.range 6).map (val (Xof n u₀ v₀ u₁ v₁ u₂ v₂)) : List ℝ) : Multiset ℝ) := by
  rw [Fin.univ_val_map]
  congr 1
  apply List.ext_getElem (by simp)
  intro i h1 h2
  have hi : i < 6 := by simpa using h2
  simp only [List.getElem_ofFn, List.getElem_map, List.getElem_range]
  unfold val Xof
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  have e : (⟨i % 6, Nat.mod_lt _ (by norm_num)⟩ : Fin 6) = ⟨i, hi⟩ := Fin.ext (Nat.mod_eq_of_lt hi)
  rw [e]
  rw [show Real.pi * (4620 * (mVec u₀ v₀ u₁ v₁ u₂ v₂ ⟨i, hi⟩ : ℝ) / n / 4620 - 1 / 2) =
    Real.pi * (mVec u₀ v₀ u₁ v₁ u₂ v₂ ⟨i, hi⟩ : ℝ) / n - Real.pi / 2 by field_simp,
    Real.cos_sub_pi_div_two]

end PolygonLines.S3
