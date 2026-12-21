import Mathlib.Tactic
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.LinearAlgebra.Dimension.Constructions

/-! The rank-three reduction and the boundary-face incidence principle for
vertex joins. These lemmas apply without any assumption of regularity. -/

namespace SphericalIncidence

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

open scoped RealInnerProductSpace

theorem chord_norm (a b : E) (t R : ℝ) (ha : ‖a‖ ^ 2 = R)
    (hb : ‖b‖ ^ 2 = R) :
    ‖(1-t) • a+t • b‖ ^ 2-R = -t*(1-t)*‖a-b‖ ^ 2 := by
  rw [norm_add_sq_real,norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs]
  rw [mul_pow,mul_pow,sq_abs,sq_abs,ha,hb]
  simp only [real_inner_smul_left,real_inner_smul_right]
  rw [norm_sub_sq_real,ha,hb]
  ring

/-- A point on a line between distinct spherical endpoints lies in the
open segment exactly when its squared norm is smaller than theirs. -/
theorem chord_inside (a b : E) (t R : ℝ) (ha : ‖a‖ ^ 2 = R)
    (hb : ‖b‖ ^ 2 = R) (hne : a≠b) :
    ‖(1-t) • a+t • b‖ ^ 2<R ↔ 0<t ∧ t<1 := by
  have hn0 : 0<‖a-b‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
  have hn : 0<‖a-b‖^2 := by positivity
  have h := chord_norm a b t R ha hb
  constructor
  · intro hx
    have ht : 0<t*(1-t) := by
      by_contra! hz
      have := mul_nonneg (neg_nonneg.mpr hz) hn.le
      nlinarith
    rcases mul_pos_iff.mp ht with ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩
    · exact ⟨h₁,by linarith⟩
    · exfalso; linarith
  · rintro ⟨ht,h₁⟩
    have hpos := mul_pos (mul_pos ht (show 0<1-t by linarith)) hn
    nlinarith

/-- A supporting linear functional attaining its maximum at an open
segment point also attains it at both endpoints. -/
theorem face_endpoints (f : E →ₗ[ℝ] ℝ) (a b : E) (t c : ℝ)
    (ht : 0<t) (ht' : t<1) (ha : f a≤c) (hb : f b≤c)
    (hx : f ((1-t) • a+t • b)=c) : f a=c ∧ f b=c := by
  simp only [map_add,map_smul,smul_eq_mul] at hx
  have h₁ : 0≤(1-t)*(c-f a) := mul_nonneg (by linarith) (sub_nonneg.mpr ha)
  have h₂ : 0≤t*(c-f b) := mul_nonneg ht.le (sub_nonneg.mpr hb)
  have hs : (1-t)*(c-f a)+t*(c-f b)=0 := by linarith
  have hz₁ : (1-t)*(c-f a)=0 := by linarith
  have hz₂ : t*(c-f b)=0 := by linarith
  exact ⟨by have := (mul_eq_zero.mp hz₁).resolve_left (by linarith); linarith,
    by have := (mul_eq_zero.mp hz₂).resolve_left ht.ne'; linarith⟩

/-- Four endpoints of two meeting vertex joins span at most three linear
dimensions. The nonzero parameter on the second line eliminates its
fourth endpoint. -/
theorem fourth_in_span (a b c d : E) (t s : ℝ) (hs : s≠0)
    (h : (1-t) • a+t • b=(1-s) • c+s • d) :
    d ∈ Submodule.span ℝ ({a,b,c} : Set E) := by
  let U := Submodule.span ℝ ({a,b,c} : Set E)
  have ha : a∈U := Submodule.subset_span (by simp)
  have hb : b∈U := Submodule.subset_span (by simp)
  have hc : c∈U := Submodule.subset_span (by simp)
  have hsd : s • d∈U := by
    rw [← show (1-t) • a+t • b-(1-s) • c=s • d by rw [h]; abel]
    exact U.sub_mem (U.add_mem (U.smul_mem _ ha) (U.smul_mem _ hb)) (U.smul_mem _ hc)
  have hh := U.smul_mem s⁻¹ hsd
  rwa [smul_smul,inv_mul_cancel₀ hs,one_smul] at hh

theorem rank_le_three (a b c d : E) (t s : ℝ) (hs : s≠0)
    (h : (1-t) • a+t • b=(1-s) • c+s • d) :
    Module.finrank ℝ (Submodule.span ℝ ({a,b,c,d} : Set E))≤3 := by
  classical
  have hspan : Submodule.span ℝ ({a,b,c,d} : Set E) = Submodule.span ℝ ({a,b,c} : Set E) := by
    apply le_antisymm
    · apply Submodule.span_le.mpr
      intro x hx
      simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact Submodule.subset_span (by simp)
      · exact Submodule.subset_span (by simp)
      · exact Submodule.subset_span (by simp)
      · exact fourth_in_span a b c x t s hs h
    · apply Submodule.span_mono
      intro x hx
      simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hx ⊢
      tauto
  rw [hspan]
  have hcard : ({a,b,c} : Finset E).card ≤3 := by
    have h₁ := Finset.card_insert_le a ({b,c} : Finset E)
    have h₂ := Finset.card_insert_le b ({c} : Finset E)
    simp at h₂
    omega
  have hdim := finrank_span_finset_le_card (R := ℝ) ({a,b,c} : Finset E)
  have hset : (↑({a,b,c} : Finset E) : Set E) = {a,b,c} := by
    ext x
    simp
  rw [Set.finrank, hset] at hdim
  exact hdim.trans hcard

/-- The central plane of a vertex line is recovered from a nonendpoint
point on that line and either endpoint. This is the geometric uniqueness
used when partitioning lines by planes through the central axis. -/
theorem central_span (a b : E) (t : ℝ) (ht : t ≠ 0) :
    Submodule.span ℝ ({(1-t) • a+t • b,a} : Set E) =
      Submodule.span ℝ ({a,b} : Set E) := by
  let x := (1-t) • a+t • b
  change Submodule.span ℝ ({x,a} : Set E) = Submodule.span ℝ ({a,b} : Set E)
  let U := Submodule.span ℝ ({x,a} : Set E)
  let V := Submodule.span ℝ ({a,b} : Set E)
  have haU : a ∈ U := Submodule.subset_span (by simp)
  have hxU : x ∈ U := Submodule.subset_span (by simp)
  have haV : a ∈ V := Submodule.subset_span (by simp)
  have hbV : b ∈ V := Submodule.subset_span (by simp)
  have hxV : x ∈ V := V.add_mem (V.smul_mem _ haV) (V.smul_mem _ hbV)
  have htb : t • b ∈ U := by
    have h := U.sub_mem hxU (U.smul_mem (1-t) haU)
    change x-(1-t) • a ∈ U at h
    rwa [show x-(1-t) • a=t • b by dsimp [x]; abel] at h
  have hbU : b ∈ U := by
    have h := U.smul_mem t⁻¹ htb
    rwa [smul_smul,inv_mul_cancel₀ ht,one_smul] at h
  apply le_antisymm
  · apply Submodule.span_le.mpr
    intro y hy
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hy
    rcases hy with rfl | rfl
    · exact hxV
    · exact haV
  · apply Submodule.span_le.mpr
    intro y hy
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hy
    rcases hy with rfl | rfl
    · exact haU
    · exact hbU

/-- Two vertex joins between the same pair of disjoint subspaces cannot
intersect away from their endpoints unless they have identical endpoints. -/
theorem cross_component_join (U V : Submodule ℝ E) (hUV : Disjoint U V)
    (a b c d : E) (ha : a ∈ U) (hc : c ∈ U) (hb : b ∈ V) (hd : d ∈ V)
    (ha1 : ‖a‖ = 1) (hb1 : ‖b‖ = 1) (hc1 : ‖c‖ = 1) (hd1 : ‖d‖ = 1)
    (t s : ℝ) (ht0 : t ≠ 0) (ht1 : t ≠ 1)
    (h : (1-t) • a + t • b = (1-s) • c + s • d) : a = c ∧ b = d := by
  have hdiff : (1-t) • a - (1-s) • c = s • d - t • b := by
    rw [sub_eq_sub_iff_add_eq_add]
    simpa [add_comm] using h
  have hu : (1-t) • a - (1-s) • c = 0 := by
    apply (Submodule.disjoint_def.mp hUV) _
    · exact U.sub_mem (U.smul_mem _ ha) (U.smul_mem _ hc)
    · rw [hdiff]
      exact V.sub_mem (V.smul_mem _ hd) (V.smul_mem _ hb)
  have hu' := sub_eq_zero.mp hu
  have hv' : t • b = s • d := by
    exact (sub_eq_zero.mp (hdiff.symm.trans hu)).symm
  have hnormU := congrArg norm hu'
  have hnormV := congrArg norm hv'
  simp only [norm_smul, Real.norm_eq_abs, ha1, hc1, hb1, hd1, mul_one] at hnormU hnormV
  have hsqU := congrArg (fun x : ℝ => x^2) hnormU
  have hsqV := congrArg (fun x : ℝ => x^2) hnormV
  rw [sq_abs, sq_abs] at hsqU hsqV
  have hts : t = s := by nlinarith
  subst s
  constructor
  · exact (smul_right_inj (sub_ne_zero.mpr ht1.symm)).mp hu'
  · exact (smul_right_inj ht0).mp hv'

#print axioms chord_norm
#print axioms chord_inside
#print axioms face_endpoints
#print axioms fourth_in_span
#print axioms rank_le_three
#print axioms central_span
#print axioms cross_component_join

end SphericalIncidence
