import PolygonLines.Families
import ElementaryCatalogueData
import ElementaryChordGeometry
import ElementaryArcGeometry
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex

/-!
# The classification reached through cyclic-convolution substitution

The import tree of this file is built in isolation from the pinned public
Paper I source; its single Galois substitution theorem is proved by
ElementarySubstitution.rational_eval_zero_iff. The CSV rows are generated
from the independent Paper XV enumeration. The equalities below connect
the published kernel-checked classifications to these exact rows.
-/

namespace ElementaryCatalogue

open PolygonLines

theorem chain_rows_match : chainRows.Perm L107 := by
  apply List.isPerm_iff.mp
  decide +kernel

theorem parameter_blocks_match :
    PB4.map (List.map (2 * ·)) =
      [[0,2310], [0,1540,3080], [0,924,1848,2772,3696],
       [0,154,1078,2002,2926,3080]] := by decide +kernel

theorem family_rows_match : familyRows.Perm families := by
  apply List.isPerm_iff.mp
  decide +kernel

/-- All minimal chains of weight at most twelve are covered by the
independently generated Paper XV catalogue. -/
theorem minimal_chain_classification {ω : ℂ} (hω : IsPrimitiveRoot ω 2310)
    {S : Multiset ℂ} (hS : IsMinimal S)
    (hroot : ∀ z ∈ S, ∃ n, 0 < n ∧ z ^ n = 1) (hw : Multiset.card S ≤ 12) :
    ∃ R ∈ chainRows, ∃ u, S = toC u ω R := by
  obtain ⟨R,hR,u,h⟩ := table107 hω hS hroot hw
  exact ⟨R, chain_rows_match.mem_iff.mpr hR, u,h⟩

/-- Complete rational six-angle classification, in the independently
generated Paper XV rows (fixed angles = k/2310, free blocks = PB4). -/
theorem angle_family_classification (α : Fin 6 → ℚ) :
    ∑ r, Real.cos (Real.pi * α r) = 0 ↔
      ∃ F ∈ familyRows,
        InFamily F (Finset.univ.val.map fun r => Real.cos (Real.pi * α r)) := by
  rw [cos_sum_eq_zero_iff]
  constructor <;> rintro ⟨F,hF,h⟩
  · exact ⟨F, family_rows_match.mem_iff.mpr hF,h⟩
  · exact ⟨F, family_rows_match.mem_iff.mp hF,h⟩

/-- Equality of cosines lifts to exactly the sign and even-integer shifts
used in §7.1. The target parameter may initially be real. -/
theorem cosine_lift (q : ℚ) (y : ℝ)
    (h : Real.cos (Real.pi * (q : ℝ)) = Real.cos (Real.pi*y)) :
    ∃ k : ℤ, y = (q : ℝ) + 2*k ∨ y = -(q : ℝ) + 2*k := by
  obtain ⟨k,hk | hk⟩ := Real.cos_eq_cos_iff.mp h
  · refine ⟨k,Or.inl ?_⟩
    have hzero : Real.pi * (y - (q:ℝ)-2*k) = 0 := by linear_combination hk
    have hp := (mul_eq_zero.mp hzero).resolve_left Real.pi_ne_zero
    linarith
  · refine ⟨k,Or.inr ?_⟩
    have hzero : Real.pi * (y + (q:ℝ)-2*k) = 0 := by linear_combination hk
    have hp := (mul_eq_zero.mp hzero).resolve_left Real.pi_ne_zero
    linarith

theorem rational_parameter_of_cosine (q : ℚ) (y : ℝ)
    (h : Real.cos (Real.pi * (q:ℝ)) = Real.cos (Real.pi*y)) :
    ∃ r : ℚ, y = (r:ℝ) := by
  obtain ⟨k, hk | hk⟩ := cosine_lift q y h
  · exact ⟨q+2*k,by push_cast; exact hk⟩
  · exact ⟨-q+2*k,by push_cast; exact hk⟩

theorem family_block_bound (F : List Nat × List Nat) (hF : F ∈ familyRows)
    (j : Nat) (hj : j ∈ F.2) : j < 4 := by
  have h : familyRows.all (fun G => G.2.all (fun k => decide (k<4))) = true := by
    decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp h F hF) j hj)

theorem block_contains_zero {j : Nat} (hj : j < 4) : 0 ∈ PB4.getD j [] := by
  interval_cases j <;> decide

/-- Since each parameter block has a zero offset, a real shift in a family
giving rational input angles can itself be represented by a rational shift.
This bridges the real-valued family theorem to the rational arc enumeration. -/
theorem rationalize_parameters (α : Fin 6 → ℚ) (F : List Nat × List Nat)
    (hF : F ∈ familyRows) (Q : List (Nat × ℝ))
    (hQ : (Q.map Prod.fst).Perm F.2)
    (hvals : Finset.univ.val.map (fun r => Real.cos (Real.pi*α r)) = famVals F Q) :
    ∃ R : List (Nat × ℚ), (R.map fun q => (q.1,(q.2:ℝ))) = Q := by
  classical
  have hrat : ∀ q ∈ Q, ∃ y : ℚ, q.2 = (y:ℝ) := by
    intro q hq
    have hj : q.1 ∈ F.2 := hQ.mem_iff.mp (List.mem_map.mpr ⟨q,hq,rfl⟩)
    have hz := block_contains_zero (family_block_bound F hF q.1 hj)
    have hmem : Real.cos (Real.pi*q.2) ∈ blockVals q.1 q.2 := by
      apply Multiset.mem_map.mpr
      exact ⟨0, Multiset.mem_coe.mpr hz, by simp⟩
    have hle : blockVals q.1 q.2 ≤ (Q.map (fun q => blockVals q.1 q.2)).sum :=
      List.le_sum_of_mem (List.mem_map.mpr ⟨q,hq,rfl⟩)
    have hm : Real.cos (Real.pi*q.2) ∈ famVals F Q := by
      unfold famVals
      exact Multiset.mem_add.mpr (Or.inr (Multiset.mem_of_le hle hmem))
    rw [← hvals] at hm
    obtain ⟨r,_,hr⟩ := Multiset.mem_map.mp hm
    exact rational_parameter_of_cosine (α r) q.2 hr
  clear hQ hvals hF F α
  induction Q with
  | nil => exact ⟨[],rfl⟩
  | cons q Q ih =>
    obtain ⟨y,hy⟩ := hrat q (by simp)
    obtain ⟨R,hR⟩ := ih (fun x hx => hrat x (List.mem_cons_of_mem _ hx))
    exact ⟨(q.1,y)::R,by simp [hR,← hy]⟩

/-- The complete family classification with rational parameters, as used
in Paper XV's exact affine search. -/
theorem rational_angle_family_classification (α : Fin 6 → ℚ) :
    ∑ r, Real.cos (Real.pi * α r) = 0 ↔
      ∃ F ∈ familyRows, ∃ Q : List (Nat × ℚ), (Q.map Prod.fst).Perm F.2 ∧
        Finset.univ.val.map (fun r => Real.cos (Real.pi * α r)) =
          famVals F (Q.map fun q => (q.1,(q.2:ℝ))) := by
  rw [angle_family_classification]
  constructor
  · rintro ⟨F,hF,Q,hQ,hvals⟩
    obtain ⟨R,hR⟩ := rationalize_parameters α F hF Q hQ hvals
    refine ⟨F,hF,R,?_,by rw [hR]; exact hvals⟩
    rw [← hR,List.map_map] at hQ
    simpa [Function.comp_def] using hQ
  · rintro ⟨F,hF,Q,hQ,hvals⟩
    exact ⟨F,hF, Q.map (fun q => (q.1,(q.2:ℝ))),
      by simpa [List.map_map,Function.comp_def] using hQ, hvals⟩

/-- A concise predicate for the exact rational angle families of §6.3. -/
def IsRationalFamily (α : Fin 6 → ℚ) : Prop :=
  ∃ F ∈ familyRows, ∃ Q : List (Nat × ℚ), (Q.map Prod.fst).Perm F.2 ∧
    Finset.univ.val.map (fun r => Real.cos (Real.pi * α r)) =
      famVals F (Q.map fun q => (q.1,(q.2:ℝ)))

/-- Positive interior arcs give concurrent chord lines exactly when the
six angles obtained by the paper's inverse map belong to the CSV families. -/
theorem interior_arc_family (g : ElementaryArcCounting.Six ℚ)
    (hg : ElementaryArcCounting.PositiveArc g) :
    let p := ElementaryArcGeometry.interiorVertices g
    (∃ z : ℂ, z ∈ lineThrough p.a p.d ∧ z ∈ lineThrough p.b p.e ∧
      z ∈ lineThrough p.c p.f) ↔
      IsRationalFamily (ElementaryArcGeometry.sixAngles (ElementaryArcCounting.interior g)) :=
  (ElementaryArcGeometry.interior_concurrent_iff_angles g hg).trans
    (rational_angle_family_classification _)

/-- Corresponding classification for finite exterior concurrence. The
explicit gap test excludes parallel lines. -/
theorem exterior_arc_family (g : ElementaryArcCounting.Six ℚ)
    (hg : ElementaryArcCounting.PositiveArc g) (hgap : g.a ≠ g.e) :
    let p := ElementaryArcGeometry.exteriorVertices g
    (∃ z : ℂ, z ∈ lineThrough p.a p.d ∧ z ∈ lineThrough p.b p.e ∧
      z ∈ lineThrough p.c p.f) ↔
      IsRationalFamily (ElementaryArcGeometry.sixAngles (ElementaryArcCounting.exterior g)) :=
  (ElementaryArcGeometry.exterior_concurrent_iff_angles g hg hgap).trans
    (rational_angle_family_classification _)

#print axioms PolygonLines.aeval_eq_zero_iff
#print axioms PolygonLines.coeff_eq_of_sum_eq_zero
#print axioms PolygonLines.mann
#print axioms PolygonLines.structure_of_minimal
#print axioms chain_rows_match
#print axioms minimal_chain_classification
#print axioms PolygonLines.conj_decomp
#print axioms family_rows_match
#print axioms angle_family_classification
#print axioms rational_angle_family_classification
#print axioms cosine_lift
#print axioms interior_arc_family
#print axioms exterior_arc_family

end ElementaryCatalogue
