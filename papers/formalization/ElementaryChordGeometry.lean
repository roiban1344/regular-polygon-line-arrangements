import PolygonLines.Galois
import TripleChordRigidity

/-!
# Geometry-to-rotation bridge (Paper XV, §§2–4)

Use the existing real line in the complex plane from Paper I; the rotation
triples are precisely the six endpoint ratios in Paper XV. This gives a
direct connection of the elementary direction-substitution proof to actual
concurrent chord lines, without imposing a circular order.
-/

namespace ElementaryChordGeometry

open PolygonLines TripleChordRigidity

variable {F : Type*} [Field F]

/-- The two triples of rotations used in equation (2.2). -/
def firstRotations (a b c d e f : F) : Triple F :=
  ⟨b/a, d/c, f/e⟩

def secondRotations (a b c d e f : F) : Triple F :=
  ⟨b/c, d/e, f/a⟩

theorem common_product (a b c d e f : F) :
    (firstRotations a b c d e f).prod = (secondRotations a b c d e f).prod := by
  simp only [firstRotations, secondRotations, Triple.prod, div_eq_mul_inv]
  ring

/-- Clearing the common nonzero denominator of the two chord products gives
the familiar determinant of the three line equations with endpoints
`(a,d), (b,e), (c,f)`. The sign arises from the chosen endpoint order. -/
theorem chord_product_difference (a b c d e f : F)
    (ha : a ≠ 0) (hc : c ≠ 0) (he : e ≠ 0) :
    a*c*e * ((firstRotations a b c d e f).chord -
      (secondRotations a b c d e f).chord) =
      -((a+d-c-f)*(a*d-b*e) - (a*d-c*f)*(a+d-b-e)) := by
  simp only [firstRotations, secondRotations, Triple.chord]
  field_simp
  ring

/-- The paper's chord-product condition is equivalent to actual concurrency
of three nonparallel chord lines of the unit circle. -/
theorem concurrent_iff_rotation_products {a b c d e f : ℂ}
    (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (hc : ‖c‖ = 1)
    (hd : ‖d‖ = 1) (he : ‖e‖ = 1) (hf : ‖f‖ = 1)
    (had : a ≠ d) (hbe : b ≠ e) (hcf : c ≠ f)
    (hn : a*d ≠ b*e) :
    (∃ p : ℂ, p ∈ lineThrough a d ∧ p ∈ lineThrough b e ∧
        p ∈ lineThrough c f) ↔
      (firstRotations a b c d e f).chord = (secondRotations a b c d e f).chord := by
  rw [PolygonLines.concurrent_iff ha hd hb he hc hf had hbe hcf hn]
  have ha0 := PolygonLines.ne_zero_of_norm_eq_one ha
  have hc0 := PolygonLines.ne_zero_of_norm_eq_one hc
  have he0 := PolygonLines.ne_zero_of_norm_eq_one he
  have h := chord_product_difference a b c d e f ha0 hc0 he0
  constructor
  · intro hh
    have hz : a*c*e * ((firstRotations a b c d e f).chord -
        (secondRotations a b c d e f).chord) = 0 := by
      rw [h, hh, sub_self, neg_zero]
    exact sub_eq_zero.mp ((mul_eq_zero.mp hz).resolve_left
      (mul_ne_zero (mul_ne_zero ha0 hc0) he0))
  · intro hh
    rw [hh, sub_self, mul_zero] at h
    exact sub_eq_zero.mp (neg_eq_zero.mp h.symm)

/-- A triple of nth roots of unity is represented by three exponents
of a primitive nth root, with the exponents in `Fin n`. -/
theorem represents_roots {n : ℕ} {z : F} (hn : 0 < n)
    (hz : IsPrimitiveRoot z n) (u : Triple F)
    (h₁ : u.x^n = 1) (h₂ : u.y^n = 1) (h₃ : u.z^n = 1) :
    ∃ t : Triple (Fin n), fromExponents z t = u := by
  have : NeZero n := ⟨hn.ne'⟩
  obtain ⟨i, hi, ei⟩ := hz.eq_pow_of_pow_eq_one h₁
  obtain ⟨j, hj, ej⟩ := hz.eq_pow_of_pow_eq_one h₂
  obtain ⟨k, hk, ek⟩ := hz.eq_pow_of_pow_eq_one h₃
  refine ⟨⟨⟨i,hi⟩,⟨j,hj⟩,⟨k,hk⟩⟩, ?_⟩
  cases u
  simp [fromExponents, ei,ej,ek]

/-- If all six endpoints are distinct, equality of the rotation multisets
forces the opposite chord products to agree (the parallel case). -/
theorem equal_rotations_parallel {a b c d e f : F}
    (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) (he : e ≠ 0)
    (hac : a ≠ c) (hbf : b ≠ f)
    (h : [(firstRotations a b c d e f).x,
          (firstRotations a b c d e f).y, (firstRotations a b c d e f).z].Perm
         [(secondRotations a b c d e f).x,
          (secondRotations a b c d e f).y, (secondRotations a b c d e f).z]) :
    a*d = b*e := by
  have hm : b/a = b/c ∨ b/a = d/e ∨ b/a = f/a := by
    have hh := h.mem_iff.mp (by simp : (firstRotations a b c d e f).x ∈
      [(firstRotations a b c d e f).x,
       (firstRotations a b c d e f).y,(firstRotations a b c d e f).z])
    simpa [firstRotations, secondRotations] using hh
  rcases hm with h1 | h2 | h3
  · have h' := (div_eq_div_iff ha hc).mp h1
    exact (hac (mul_left_cancel₀ hb h').symm).elim
  · have h' := (div_eq_div_iff ha he).mp h2
    linear_combination -h'
  · exact (hbf ((div_left_inj' ha).mp h3)).elim

private theorem one_sub_div_ne_zero {a b : F} (ha : a ≠ 0) (hab : a ≠ b) :
    1 - b/a ≠ 0 := by
  intro h
  have h' := (eq_div_iff ha).mp (sub_eq_zero.mp h)
  exact hab (by simpa using h')

/-- When the rotation order is odd, six distinct nth roots cannot form a
concurrent triple of chord lines. This uses the elementary doubling theorem
rather than a finite catalogue. -/
theorem odd_no_concurrent_three {n : ℕ} {z a b c d e f : ℂ}
    (hn : 0 < n) (hz : IsPrimitiveRoot z n) (hodd : Nat.Coprime 2 n)
    (ha : a^n = 1) (hb : b^n = 1) (hc : c^n = 1)
    (hd : d^n = 1) (he : e^n = 1) (hf : f^n = 1)
    (hdist : [a,b,c,d,e,f].Nodup) :
    ¬ ∃ p : ℂ, p ∈ lineThrough a d ∧ p ∈ lineThrough b e ∧
      p ∈ lineThrough c f := by
  intro hconc
  have na : ‖a‖ = 1 := Complex.norm_eq_one_of_pow_eq_one ha hn.ne'
  have nb : ‖b‖ = 1 := Complex.norm_eq_one_of_pow_eq_one hb hn.ne'
  have nc : ‖c‖ = 1 := Complex.norm_eq_one_of_pow_eq_one hc hn.ne'
  have nd : ‖d‖ = 1 := Complex.norm_eq_one_of_pow_eq_one hd hn.ne'
  have ne : ‖e‖ = 1 := Complex.norm_eq_one_of_pow_eq_one he hn.ne'
  have nf : ‖f‖ = 1 := Complex.norm_eq_one_of_pow_eq_one hf hn.ne'
  have ha0 := PolygonLines.ne_zero_of_norm_eq_one na
  have hb0 := PolygonLines.ne_zero_of_norm_eq_one nb
  have hc0 := PolygonLines.ne_zero_of_norm_eq_one nc
  have he0 := PolygonLines.ne_zero_of_norm_eq_one ne
  simp only [List.nodup_cons,List.nodup_nil,List.mem_cons,List.not_mem_nil,
    or_false,not_or,and_true] at hdist
  have hab : a ≠ b := by tauto
  have hcd : c ≠ d := by tauto
  have hef : e ≠ f := by tauto
  have had : a ≠ d := by tauto
  have hbe : b ≠ e := by tauto
  have hcf : c ≠ f := by tauto
  have hac : a ≠ c := by tauto
  have hbf : b ≠ f := by tauto
  have hne : a*d ≠ b*e := by
    apply (PolygonLines.exists_mem_inter_iff na nd nb ne had hbe
      (by tauto) (by tauto)).mp
    obtain ⟨p,hp,hq,_⟩ := hconc
    exact ⟨p,hp,hq⟩
  have hEq := (concurrent_iff_rotation_products na nb nc nd ne nf had hbe hcf hne).mp hconc
  let u := firstRotations a b c d e f
  let v := secondRotations a b c d e f
  have hU : u.chord ≠ 0 := by
    exact mul_ne_zero
      (mul_ne_zero (one_sub_div_ne_zero ha0 hab) (one_sub_div_ne_zero hc0 hcd))
      (one_sub_div_ne_zero he0 hef)
  obtain ⟨U,hU'⟩ := represents_roots hn hz u
    (by simp [u,firstRotations, div_pow,ha,hb])
    (by simp [u,firstRotations, div_pow,hc,hd])
    (by simp [u,firstRotations, div_pow,he,hf])
  obtain ⟨V,hV'⟩ := represents_roots hn hz v
    (by simp [v,secondRotations, div_pow,hb,hc])
    (by simp [v,secondRotations, div_pow,hd,he])
    (by simp [v,secondRotations, div_pow,hf,ha])
  have hProd : u.prod = v.prod := common_product _ _ _ _ _ _
  have hcoeff : u.sameCoefficients v := by
    rw [← hU', ← hV']
    apply odd_order_rigidity hn hz hodd U V
    · simpa [hU',hV'] using hProd
    · simpa [hU',hV'] using hEq
    · simpa [hU'] using hU
  exact hne (equal_rotations_parallel ha0 hb0 hc0 he0 hac hbf
    (Triple.same_coefficients_perm u v hcoeff))

/-- An endpoint belongs to the actual real line through the two endpoints. -/
theorem endpoint_mem_line (a b : ℂ) :
    a ∈ lineThrough a b ∧ b ∈ lineThrough a b := by
  exact ⟨⟨0,by simp⟩,⟨1,by push_cast; ring⟩⟩

/-- Two different chords through a nonvertex point have disjoint endpoints. -/
theorem disjoint_endpoints {a b c d p : ℂ}
    (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (hc : ‖c‖ = 1) (hd : ‖d‖ = 1)
    (hab : a ≠ b) (hcd : c ≠ d)
    (hone : ¬ (a = c ∧ b = d)) (htwo : ¬ (a = d ∧ b = c))
    (hp : p ∈ lineThrough a b) (hq : p ∈ lineThrough c d)
    (hpa : p ≠ a) (hpb : p ≠ b) :
    a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d := by
  have hne := (PolygonLines.exists_mem_inter_iff ha hb hc hd hab hcd hone htwo).mp
    ⟨p,hp,hq⟩
  have unique {x : ℂ} (hx : x ∈ lineThrough a b) (hy : x ∈ lineThrough c d) :
      p = x := PolygonLines.eq_of_mem_inter ha hb hc hd hab hcd hne hp hq hx hy
  obtain ⟨h₁,h₂⟩ := endpoint_mem_line a b
  obtain ⟨h₃,h₄⟩ := endpoint_mem_line c d
  refine ⟨?_,?_,?_,?_⟩
  · intro h
    exact hpa (unique h₁ (h ▸ h₃))
  · intro h
    exact hpa (unique h₁ (h ▸ h₄))
  · intro h
    exact hpb (unique h₂ (h ▸ h₃))
  · intro h
    exact hpb (unique h₂ (h ▸ h₄))

/-- Every finite nonvertex intersection of an odd regular polygon has
at most two incident lines. Chords are represented by their unordered
two-element sets of endpoints. -/
theorem odd_nonvertex_multiplicity_le_two {n : ℕ} {z p : ℂ}
    (hn : 0 < n) (hz : IsPrimitiveRoot z n) (hodd : Nat.Coprime 2 n)
    (hpoint : p^n ≠ 1) (S : Finset (Finset ℂ))
    (hS : ∀ T ∈ S, ∃ a b : ℂ, a ≠ b ∧ T = {a,b} ∧
      a^n = 1 ∧ b^n = 1 ∧ p ∈ lineThrough a b) :
    S.card ≤ 2 := by
  classical
  by_contra! hcard
  obtain ⟨A,B,C,hA,hB,hC,hAB,hAC,hBC⟩ := Finset.two_lt_card_iff.mp hcard
  obtain ⟨a,d,had,rfl,ha,hd,hp⟩ := hS A hA
  obtain ⟨b,e,hbe,rfl,hb,he,hq⟩ := hS B hB
  obtain ⟨c,f,hcf,rfl,hc,hf,hr⟩ := hS C hC
  have notSame {x y u v : ℂ} (h : ({x,y} : Finset ℂ) ≠ {u,v}) :
      ¬ (x = u ∧ y = v) ∧ ¬ (x = v ∧ y = u) := by
    constructor
    · rintro ⟨rfl,rfl⟩
      exact h rfl
    · rintro ⟨rfl,rfl⟩
      apply h
      ext w
      simp [or_comm]
  have normOne {x : ℂ} (hx : x^n = 1) : ‖x‖ = 1 :=
    Complex.norm_eq_one_of_pow_eq_one hx hn.ne'
  have pointNe {x : ℂ} (hx : x^n = 1) : p ≠ x := by
    intro h
    exact hpoint (h ▸ hx)
  obtain ⟨hab,hae,hdb,hde⟩ := disjoint_endpoints
    (normOne ha) (normOne hd) (normOne hb) (normOne he)
    had hbe (notSame hAB).1 (notSame hAB).2 hp hq (pointNe ha) (pointNe hd)
  obtain ⟨hac,haf,hdc,hdf⟩ := disjoint_endpoints
    (normOne ha) (normOne hd) (normOne hc) (normOne hf)
    had hcf (notSame hAC).1 (notSame hAC).2 hp hr (pointNe ha) (pointNe hd)
  obtain ⟨hbc,hbf,hec,hef⟩ := disjoint_endpoints
    (normOne hb) (normOne he) (normOne hc) (normOne hf)
    hbe hcf (notSame hBC).1 (notSame hBC).2 hq hr (pointNe hb) (pointNe he)
  exact odd_no_concurrent_three hn hz hodd ha hb hc hd he hf
    (by simp [hab,hac,had,hae,haf,hbc,hdb.symm,hbe,hbf,hdc.symm,
      hec.symm,hcf,hde,hdf,hef]) ⟨p,hp,hq,hr⟩

/-- A mirror pair in equation (6.1): the inverse of the rotated direction is
the negative rotation of the product of the other two directions. -/
theorem inverse_rotated_direction (a b c h J : F)
    (hh : h ≠ 0) (hJ : J^2 = -1) (ht : a*b*c = h^2) :
    (J/h*a)⁻¹ = -(J/h)*(b*c) := by
  have hmul : (J/h*a) * (-(J/h)*(b*c)) = 1 := by
    calc
      _ = -(J^2)/(h^2)*(a*b*c) := by ring
      _ = 1 := by rw [hJ,neg_neg,ht]; field_simp
  exact (eq_inv_of_mul_eq_one_right hmul).symm

/-- Sum of the three rotated directions and their inverse directions. -/
def reflectedSum (u : Triple F) (h J : F) : F :=
    (J/h*u.x) + (J/h*u.x)⁻¹ +
    ((J/h*u.y) + (J/h*u.y)⁻¹) +
    ((J/h*u.z) + (J/h*u.z)⁻¹)

theorem reflected_sum_formula (u : Triple F) (h J : F)
    (hh : h ≠ 0) (hJ : J^2 = -1) (ht : u.prod = h^2) :
    reflectedSum u h J = (J/h)*(u.total-u.pairs) := by
  have h₁ : u.x*u.y*u.z = h^2 := ht
  have h₂ : u.y*u.z*u.x = h^2 := by linear_combination h₁
  have h₃ : u.z*u.x*u.y = h^2 := by linear_combination h₁
  simp only [reflectedSum, Triple.total, Triple.pairs,
    inverse_rotated_direction _ _ _ _ _ hh hJ h₁,
    inverse_rotated_direction _ _ _ _ _ hh hJ h₂,
    inverse_rotated_direction _ _ _ _ _ hh hJ h₃]
  ring

/-- Equation (6.1) is equivalent to the equality of chord products in
equation (2.2). The common half-turn and quarter-turn are expressed
algebraically by `h^2 = t` and `J^2 = -1`. -/
theorem twelve_direction_closure_iff (u v : Triple F) (h J : F)
    (hh : h ≠ 0) (hJ : J^2 = -1) (hu : u.prod = h^2)
    (hv : v.prod = h^2) :
    reflectedSum u h J + reflectedSum v h (-J) = 0 ↔
      u.chord = v.chord := by
  have hJ' : (-J)^2 = -1 := by rw [neg_sq,hJ]
  have hJ0 : J ≠ 0 := by
    intro hz
    rw [hz,zero_pow (by decide : (2:ℕ) ≠ 0)] at hJ
    exact neg_ne_zero.mpr one_ne_zero hJ.symm
  rw [reflected_sum_formula u h J hh hJ hu,
      reflected_sum_formula v h (-J) hh hJ' hv,
      Triple.chord_expand,Triple.chord_expand,hu,hv]
  have hfac : J/h*(u.total-u.pairs) + -J/h*(v.total-v.pairs) =
      (J/h)*(u.total-u.pairs-v.total+v.pairs) := by ring
  rw [hfac]
  constructor
  · intro he
    have hz := (mul_eq_zero.mp he).resolve_left (div_ne_zero hJ0 hh)
    linear_combination -hz
  · intro he
    have hz : u.total-u.pairs-v.total+v.pairs=0 := by linear_combination -he
    rw [hz,mul_zero]

/-- The extension step of §7.2. Each further line must pass through the
unique point determined by the shared pair. -/
theorem shared_pair_extension {ι : Type*} (A B : Set ℂ) (C : ι → Set ℂ)
    (hp : ∃! p, p ∈ A ∧ p ∈ B) :
    (∃ p, p ∈ A ∧ p ∈ B ∧ ∀ i, p ∈ C i) ↔
      ∀ i, ∃ p, p ∈ A ∧ p ∈ B ∧ p ∈ C i := by
  constructor
  · rintro ⟨p,ha,hb,hc⟩ i
    exact ⟨p,ha,hb,hc i⟩
  · intro h
    obtain ⟨p,hp,huniq⟩ := hp
    refine ⟨p,hp.1,hp.2,?_⟩
    intro i
    obtain ⟨q,ha,hb,hc⟩ := h i
    exact (huniq q ⟨ha,hb⟩) ▸ hc

#print axioms concurrent_iff_rotation_products
#print axioms represents_roots
#print axioms equal_rotations_parallel
#print axioms odd_no_concurrent_three
#print axioms odd_nonvertex_multiplicity_le_two
#print axioms twelve_direction_closure_iff
#print axioms shared_pair_extension

end ElementaryChordGeometry
