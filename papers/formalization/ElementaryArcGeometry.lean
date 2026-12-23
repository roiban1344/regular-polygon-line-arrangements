import ElementaryChordGeometry
import ElementaryArcCounting

/-!
# The arc formulas in §7.1

A rational number denotes a half turn in the rotation field. For each of
the two circular orders the six successive arcs determine the actual six
endpoint rotations, and their chord-product criterion is the six mirror
angle condition used in the enumeration. The exterior half turn appears
explicitly as a change of sign of the mirror sum.
-/

namespace ElementaryArcGeometry

open ElementaryArcCounting ElementaryChordGeometry TripleChordRigidity

noncomputable def direction (q : ℚ) : ℂ :=
  Complex.exp ((↑(Real.pi * (q : ℝ)) : ℂ) * Complex.I)

theorem direction_add (a b : ℚ) : direction (a+b) = direction a * direction b := by
  rw [direction,direction,direction,← Complex.exp_add]
  congr 1
  push_cast
  ring

theorem direction_neg (a : ℚ) : direction (-a) = (direction a)⁻¹ := by
  rw [direction,direction,← Complex.exp_neg]
  congr 1
  push_cast
  ring

theorem direction_sub (a b : ℚ) : direction (a-b) = direction a / direction b := by
  rw [sub_eq_add_neg,direction_add,direction_neg,div_eq_mul_inv]

theorem direction_ne_zero (a : ℚ) : direction a ≠ 0 := Complex.exp_ne_zero _

@[simp] theorem direction_zero : direction 0 = 1 := by simp [direction]

@[simp] theorem direction_one : direction 1 = -1 := by
  simp [direction]

@[simp] theorem direction_half : direction (1/2) = Complex.I := by
  unfold direction
  convert Complex.exp_pi_div_two_mul_I using 2
  push_cast
  ring

@[simp] theorem direction_two : direction 2 = 1 := by
  rw [show (2:ℚ)=1+1 by norm_num,direction_add,direction_one]
  norm_num

theorem direction_three_halves : direction (3/2) = -Complex.I := by
  rw [show (3/2:ℚ)=1+1/2 by norm_num,direction_add,direction_one,direction_half]
  ring

noncomputable def mirror (q : ℚ) : ℂ := direction q + (direction q)⁻¹

theorem mirror_neg (q : ℚ) : mirror (-q) = mirror q := by
  rw [mirror,mirror,direction_neg, inv_inv]
  ring

theorem mirror_add_two (q : ℚ) : mirror (q+2) = mirror q := by
  simp [mirror,direction_add]

theorem mirror_add_one (q : ℚ) : mirror (q+1) = -mirror q := by
  simp [mirror,direction_add,neg_add_rev]
  ring

theorem mirror_eq_cos (q : ℚ) : mirror q = (2 : ℂ) * ↑(Real.cos (Real.pi*(q:ℝ))) := by
  rw [mirror,direction,← Complex.exp_neg, Complex.ofReal_cos,Complex.cos]
  ring

noncomputable def sumMirror (x : Six ℚ) : ℂ :=
  mirror (x.a-1/2)+mirror (x.b-1/2)+mirror (x.c-1/2)+
    mirror (x.d-1/2)+mirror (x.e-1/2)+mirror (x.f-1/2)

def sixAngles (x : Six ℚ) : Fin 6 → ℚ :=
  ![x.a-1/2,x.b-1/2,x.c-1/2,x.d-1/2,x.e-1/2,x.f-1/2]

theorem mirror_zero_iff (x : Six ℚ) :
    sumMirror x = 0 ↔ ∑ i, Real.cos (Real.pi*(sixAngles x i : ℝ)) = 0 := by
  have h : sumMirror x = (↑(2*∑ i, Real.cos (Real.pi*(sixAngles x i : ℝ))) : ℂ) := by
    simp only [sumMirror,mirror_eq_cos,sixAngles,Fin.sum_univ_succ,
      Matrix.cons_val_zero,Matrix.cons_val_succ,Fin.sum_univ_zero,add_zero]
    push_cast
    ring
  rw [h,Complex.ofReal_eq_zero,mul_eq_zero]
  simp

/-- Endpoints in the interior order, starting at direction one. -/
noncomputable def interiorVertices (g : Six ℚ) : Six ℂ :=
  ⟨1, direction (2*g.a), direction (2*(g.a+g.b)),
   direction (2*(g.a+g.b+g.c)), direction (2*(g.a+g.b+g.c+g.d)),
   direction (2*(g.a+g.b+g.c+g.d+g.e))⟩

/-- Endpoints in the exterior order ABCFED (returned as ABCDEF). -/
noncomputable def exteriorVertices (g : Six ℚ) : Six ℂ :=
  ⟨1, direction (2*g.a), direction (2*(g.a+g.b)),
   direction (2*(g.a+g.b+g.c+g.d+g.e)), direction (2*(g.a+g.b+g.c+g.d)),
   direction (2*(g.a+g.b+g.c))⟩

noncomputable def insideU (g : Six ℚ) : Triple ℂ :=
  ⟨direction (2*g.a),direction (2*g.c),direction (2*g.e)⟩
noncomputable def insideV (g : Six ℚ) : Triple ℂ :=
  ⟨direction (-2*g.b),direction (-2*g.d),direction (2*(1-g.f))⟩
noncomputable def outsideU (g : Six ℚ) : Triple ℂ :=
  ⟨direction (2*g.a),direction (2*(g.c+g.d+g.e)),direction (-2*g.d)⟩
noncomputable def outsideV (g : Six ℚ) : Triple ℂ :=
  ⟨direction (-2*g.b),direction (2*g.e),direction (2*(g.a+g.b+g.c))⟩

theorem inside_rotations (g : Six ℚ) (ht : g.total=1) :
    let p := interiorVertices g
    firstRotations p.a p.b p.c p.d p.e p.f = insideU g ∧
      secondRotations p.a p.b p.c p.d p.e p.f = insideV g := by
  dsimp [interiorVertices,firstRotations,secondRotations,insideU,insideV]
  simp only [div_one, ← direction_sub, Triple.mk.injEq]
  dsimp [Six.total] at ht
  refine ⟨⟨trivial,?_,?_⟩,⟨?_,?_,?_⟩⟩ <;> congr 1
  · ring
  · ring
  · ring
  · ring
  · linear_combination 2*ht

theorem outside_rotations (g : Six ℚ) :
    let p := exteriorVertices g
    firstRotations p.a p.b p.c p.d p.e p.f = outsideU g ∧
      secondRotations p.a p.b p.c p.d p.e p.f = outsideV g := by
  dsimp [exteriorVertices,firstRotations,secondRotations,outsideU,outsideV]
  simp only [div_one, ← direction_sub, Triple.mk.injEq]
  refine ⟨⟨trivial,?_,?_⟩,⟨?_,?_,trivial⟩⟩ <;> congr 1 <;> ring

theorem rotated_mirrors (a b c T J : ℚ) :
    reflectedSum ⟨direction a,direction b,direction c⟩
        (direction T) (direction J) =
      mirror (J-T+a)+mirror (J-T+b)+mirror (J-T+c) := by
  simp only [reflectedSum,mirror,← direction_sub,← direction_add]

def alternating (g : Six ℚ) : ℚ := g.a+g.c+g.e

theorem inside_products (g : Six ℚ) (ht : g.total=1) :
    (insideU g).prod = (direction (alternating g))^2 ∧
      (insideV g).prod = (direction (alternating g))^2 := by
  simp only [insideU,insideV,Triple.prod,pow_two,← direction_add,alternating]
  dsimp [Six.total] at ht
  constructor <;> congr 1
  · ring
  · linear_combination -2*ht

theorem outside_products (g : Six ℚ) :
    (outsideU g).prod = (direction (alternating g))^2 ∧
      (outsideV g).prod = (direction (alternating g))^2 := by
  simp only [outsideU,outsideV,Triple.prod,pow_two,← direction_add,alternating]
  constructor <;> congr 1 <;> ring

/-- In the interior order, reverse each of the first three representatives
and keep the other three, modulo two. -/
theorem interior_mirror_formula (g : Six ℚ) (ht : g.total=1) :
    reflectedSum (insideU g) (direction (alternating g)) Complex.I +
      reflectedSum (insideV g) (direction (alternating g)) (-Complex.I) =
      sumMirror (ElementaryArcCounting.interior g) := by
  rw [← direction_three_halves,← direction_half]
  simp only [insideU,insideV,rotated_mirrors,sumMirror,ElementaryArcCounting.interior]
  dsimp [Six.total] at ht
  have h₁ : 1/2-alternating g+2*g.a = -(g.c+g.e-g.a-1/2) := by unfold alternating; ring
  have h₂ : 1/2-alternating g+2*g.c = -(g.e+g.a-g.c-1/2) := by unfold alternating; ring
  have h₃ : 1/2-alternating g+2*g.e = -(g.a+g.c-g.e-1/2) := by unfold alternating; ring
  have h₄ : 3/2-alternating g+-2*g.b = 1+g.d+g.f-g.b-1/2 := by
    unfold alternating; linear_combination -ht
  have h₅ : 3/2-alternating g+-2*g.d = 1+g.f+g.b-g.d-1/2 := by
    unfold alternating; linear_combination -ht
  have h₆ : 3/2-alternating g+2*(1-g.f) = 1+g.b+g.d-g.f-1/2+2 := by
    unfold alternating; linear_combination -ht
  rw [h₁,h₂,h₃,h₄,h₅,h₆,mirror_neg,mirror_neg,mirror_neg,mirror_add_two]
  ring

/-- A common half turn and reversal of the latter representatives gives
the exterior arc formulas, with the mirror sum negated. -/
theorem exterior_mirror_formula (g : Six ℚ) :
    reflectedSum (outsideU g) (direction (alternating g)) Complex.I +
      reflectedSum (outsideV g) (direction (alternating g)) (-Complex.I) =
      -sumMirror (exterior g) := by
  rw [← direction_three_halves,← direction_half]
  simp only [outsideU,outsideV,rotated_mirrors,sumMirror,exterior]
  have h₁ : 1/2-alternating g+2*g.a = (g.a-g.c-g.e-1/2)+1 := by unfold alternating; ring
  have h₂ : 1/2-alternating g+2*(g.c+g.d+g.e) = (-g.a+g.c+2*g.d+g.e-1/2)+1 := by unfold alternating; ring
  have h₃ : 1/2-alternating g+-2*g.d = (-g.a-g.c-2*g.d-g.e-1/2)+1 := by unfold alternating; ring
  have h₄ : 3/2-alternating g+-2*g.b = -(g.a+2*g.b+g.c+g.e-1/2)+1 := by unfold alternating; ring
  have h₅ : 3/2-alternating g+2*g.e = -(g.a+g.c-g.e-1/2)+1 := by unfold alternating; ring
  have h₆ : 3/2-alternating g+2*(g.a+g.b+g.c) = -(-g.a-2*g.b-g.c+g.e-1/2)+1 := by unfold alternating; ring
  rw [h₁,h₂,h₃,h₄,h₅,h₆]
  simp only [mirror_add_one,mirror_neg]
  ring

theorem interior_arc_condition (g : Six ℚ) (ht : g.total=1) :
    (insideU g).chord = (insideV g).chord ↔
      ∑ i, Real.cos (Real.pi*(sixAngles (ElementaryArcCounting.interior g) i : ℝ)) = 0 := by
  obtain ⟨hu,hv⟩ := inside_products g ht
  rw [← mirror_zero_iff,← interior_mirror_formula g ht]
  exact (twelve_direction_closure_iff _ _ _ _
    (direction_ne_zero _) Complex.I_sq hu hv).symm

theorem exterior_arc_condition (g : Six ℚ) :
    (outsideU g).chord = (outsideV g).chord ↔
      ∑ i, Real.cos (Real.pi*(sixAngles (exterior g) i : ℝ)) = 0 := by
  obtain ⟨hu,hv⟩ := outside_products g
  rw [← mirror_zero_iff,← neg_eq_zero,← exterior_mirror_formula g]
  exact (twelve_direction_closure_iff _ _ _ _
    (direction_ne_zero _) Complex.I_sq hu hv).symm

@[simp] theorem direction_norm (q : ℚ) : ‖direction q‖ = 1 :=
  Complex.norm_exp_ofReal_mul_I _

/-- Equal rotations differ by an even integer number of half turns. -/
theorem direction_equal_shift {a b : ℚ} (h : direction a = direction b) :
    ∃ k : ℤ, a-b = 2*(k:ℚ) := by
  unfold direction at h
  obtain ⟨k,hk⟩ := Complex.exp_eq_exp_iff_exists_int.mp h
  have him := congrArg Complex.im hk
  simp [Complex.mul_im,Complex.mul_re] at him
  have hzero : Real.pi * ((a:ℝ)-(b:ℝ)-2*(k:ℝ))=0 := by linear_combination him
  have heq := (mul_eq_zero.mp hzero).resolve_left Real.pi_ne_zero
  refine ⟨k,?_⟩
  have hrat : a-b-2*(k:ℚ)=0 := by exact_mod_cast heq
  linarith

/-- Distinct rational angles in one full turn give distinct circle points. -/
theorem direction_ne_of_lt {a b : ℚ} (ha : 0 ≤ a) (hab : a < b) (hb : b < 2) :
    direction a ≠ direction b := by
  intro h
  obtain ⟨k,hrat⟩ := direction_equal_shift h
  have hklo : (-1:ℚ) < k := by linarith
  have hkhi : (k:ℚ) < 0 := by linarith
  have hklo' : (-1:ℤ) < k := by exact_mod_cast hklo
  have hkhi' : k < 0 := by exact_mod_cast hkhi
  omega

theorem interior_not_parallel (g : Six ℚ) (hg : PositiveArc g) :
    (interiorVertices g).a*(interiorVertices g).d ≠
      (interiorVertices g).b*(interiorVertices g).e := by
  obtain ⟨ha,hb,hc,hd,he,hf,ht⟩ := hg
  dsimp [Six.total] at ht
  intro h
  simp only [interiorVertices,one_mul,← direction_add] at h
  obtain ⟨k,hk⟩ := direction_equal_shift h
  have hlo : (-1:ℚ)<k := by linarith
  have hhi : (k:ℚ)<0 := by linarith
  have hl : (-1:ℤ)<k := by exact_mod_cast hlo
  have hh : k<0 := by exact_mod_cast hhi
  omega

/-- For the exterior order the first two chords are parallel exactly when
the first and fifth gaps agree. -/
theorem exterior_parallel_iff (g : Six ℚ) (hg : PositiveArc g) :
    (exteriorVertices g).a*(exteriorVertices g).d =
      (exteriorVertices g).b*(exteriorVertices g).e ↔ g.a = g.e := by
  obtain ⟨ha,hb,hc,hd,he,hf,ht⟩ := hg
  dsimp [Six.total] at ht
  simp only [exteriorVertices,one_mul,← direction_add]
  constructor
  · intro h
    obtain ⟨k,hk⟩ := direction_equal_shift h
    have hlo : (-1:ℚ)<k := by linarith
    have hhi : (k:ℚ)<1 := by linarith
    have hl : (-1:ℤ)<k := by exact_mod_cast hlo
    have hh : k<1 := by exact_mod_cast hhi
    have hk0 : k=0 := by omega
    rw [hk0,Int.cast_zero,mul_zero] at hk
    linarith
  · intro h
    congr 1
    linarith

/-- The actual chord lines from strictly positive interior arcs meet
exactly under the six-angle condition, provided the first two lines are
nonparallel. -/
theorem interior_concurrent_iff_angles (g : Six ℚ) (hg : PositiveArc g) :
    let p := interiorVertices g
    (∃ z : ℂ, z ∈ PolygonLines.lineThrough p.a p.d ∧
      z ∈ PolygonLines.lineThrough p.b p.e ∧
      z ∈ PolygonLines.lineThrough p.c p.f) ↔
      ∑ i, Real.cos (Real.pi*(sixAngles (ElementaryArcCounting.interior g) i : ℝ))=0 := by
  have hn := interior_not_parallel g hg
  obtain ⟨ha,hb,hc,hd,he,hf,ht⟩ := hg
  let p := interiorVertices g
  change (∃ z : ℂ, z ∈ PolygonLines.lineThrough p.a p.d ∧
      z ∈ PolygonLines.lineThrough p.b p.e ∧
      z ∈ PolygonLines.lineThrough p.c p.f) ↔ _
  have hsum := ht
  dsimp [Six.total] at hsum
  have had : p.a ≠ p.d := by
    change 1 ≠ direction _
    rw [← direction_zero]
    apply direction_ne_of_lt <;> linarith
  have hbe : p.b ≠ p.e := by
    apply direction_ne_of_lt <;> linarith
  have hcf : p.c ≠ p.f := by
    apply direction_ne_of_lt <;> linarith
  obtain ⟨hU,hV⟩ := inside_rotations g ht
  rw [concurrent_iff_rotation_products
      (by simp [p,interiorVertices]) (by simp [p,interiorVertices])
      (by simp [p,interiorVertices]) (by simp [p,interiorVertices])
      (by simp [p,interiorVertices]) (by simp [p,interiorVertices])
      had hbe hcf hn, hU,hV,interior_arc_condition g ht]

/-- The same geometric-to-angle equivalence in the nested exterior order. -/
theorem exterior_concurrent_iff_angles (g : Six ℚ) (hg : PositiveArc g)
    (hgap : g.a ≠ g.e) :
    let p := exteriorVertices g
    (∃ z : ℂ, z ∈ PolygonLines.lineThrough p.a p.d ∧
      z ∈ PolygonLines.lineThrough p.b p.e ∧
      z ∈ PolygonLines.lineThrough p.c p.f) ↔
      ∑ i, Real.cos (Real.pi*(sixAngles (exterior g) i : ℝ))=0 := by
  have hn := (exterior_parallel_iff g hg).not.mpr hgap
  obtain ⟨ha,hb,hc,hd,he,hf,ht⟩ := hg
  let p := exteriorVertices g
  change (∃ z : ℂ, z ∈ PolygonLines.lineThrough p.a p.d ∧
      z ∈ PolygonLines.lineThrough p.b p.e ∧
      z ∈ PolygonLines.lineThrough p.c p.f) ↔ _
  dsimp [Six.total] at ht
  have had : p.a ≠ p.d := by
    change 1 ≠ direction _
    rw [← direction_zero]
    apply direction_ne_of_lt <;> linarith
  have hbe : p.b ≠ p.e := by
    apply direction_ne_of_lt <;> linarith
  have hcf : p.c ≠ p.f := by
    apply direction_ne_of_lt <;> linarith
  obtain ⟨hU,hV⟩ := outside_rotations g
  rw [concurrent_iff_rotation_products
      (by simp [p,exteriorVertices]) (by simp [p,exteriorVertices])
      (by simp [p,exteriorVertices]) (by simp [p,exteriorVertices])
      (by simp [p,exteriorVertices]) (by simp [p,exteriorVertices])
      had hbe hcf hn, hU,hV,exterior_arc_condition]

#print axioms inside_rotations
#print axioms outside_rotations
#print axioms interior_mirror_formula
#print axioms exterior_mirror_formula
#print axioms interior_arc_condition
#print axioms exterior_arc_condition
#print axioms interior_concurrent_iff_angles
#print axioms exterior_concurrent_iff_angles
#print axioms interior_not_parallel
#print axioms exterior_parallel_iff

end ElementaryArcGeometry
