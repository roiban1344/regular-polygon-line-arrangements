import Mathlib.Tactic

/-!
# Exterior pencils reconstructed from interior triples on a fixed chord

The synthetic proof uses power of a point and similarity of triangles.
Here the arc substitutions, lattice-preserving inverse, common anchors,
and equality of the normalized chord-ratio products are formalized.
-/

namespace ElementaryExteriorPencils

@[ext] structure Arcs where
  a : ℚ
  b : ℚ
  c : ℚ
  d : ℚ
  e : ℚ
  f : ℚ

def total (g : Arcs) : ℚ := g.a+g.b+g.c+g.d+g.e+g.f

def positive (g : Arcs) : Prop :=
  0 < g.a ∧ 0 < g.b ∧ 0 < g.c ∧ 0 < g.d ∧ 0 < g.e ∧ 0 < g.f

def outer (g : Arcs) : Prop := positive g ∧ g.a < g.e ∧ g.b < g.d

def inner (h : Arcs) : Prop := positive h ∧ h.c < h.a ∧ h.d < h.f

def toInner (g : Arcs) : Arcs :=
  ⟨g.a+g.f, g.e-g.a, g.a, g.b, g.d-g.b, g.b+g.c⟩

def toOuter (h : Arcs) : Arcs :=
  ⟨h.c, h.d, h.f-h.d, h.e+h.d, h.b+h.c, h.a-h.c⟩

theorem outer_inner_inverse (g : Arcs) : toOuter (toInner g) = g := by
  ext <;> simp [toOuter,toInner]

theorem inner_outer_inverse (h : Arcs) : toInner (toOuter h) = h := by
  ext <;> simp [toOuter,toInner]

theorem toInner_total (g : Arcs) : total (toInner g) = total g := by
  simp only [total,toInner]
  ring

theorem toOuter_total (h : Arcs) : total (toOuter h) = total h := by
  simp only [total,toOuter]
  ring

theorem outer_to_inner (g : Arcs) (hg : outer g) : inner (toInner g) := by
  obtain ⟨⟨ha,hb,hc,hd,he,hf⟩,hae,hbd⟩ := hg
  unfold inner positive toInner
  exact ⟨⟨by linarith,by linarith,ha,hb,by linarith,by linarith⟩,by linarith,by linarith⟩

theorem inner_to_outer (h : Arcs) (hh : inner h) : outer (toOuter h) := by
  obtain ⟨⟨ha,hb,hc,hd,he,hf⟩,hca,hdf⟩ := hh
  unfold outer positive toOuter
  exact ⟨⟨hc,hd,by linarith,by linarith,by linarith,by linarith⟩,by linarith,by linarith⟩

/-- The image cannot be a central diameter triple. -/
theorem inner_noncentral (h : Arcs) (hh : inner h) :
    ¬ (h.a = h.d ∧ h.b = h.e ∧ h.c = h.f) := by
  obtain ⟨_,hca,hdf⟩ := hh
  rintro ⟨had,_,hcf⟩
  linarith

def outerAngles (g : Arcs) : Arcs :=
  ⟨-g.a-g.c-2*g.d-g.e, g.a+2*g.b+g.c+g.e,
   -g.a-2*g.b-g.c+g.e, -g.a+g.c+2*g.d+g.e,
   g.a-g.c-g.e, g.a+g.c-g.e⟩

def innerAngles (h : Arcs) : Arcs :=
  ⟨h.c+h.e-h.a, h.e+h.a-h.c, h.a+h.c-h.e,
   1+h.d+h.f-h.b, 1+h.f+h.b-h.d, 1+h.b+h.d-h.f⟩

/-- The transform uses exactly the same six angular arguments modulo
two, after negating all six centered angles and permuting them. -/
theorem angle_transform (g : Arcs) (ht : total g = 1) :
    let x := outerAngles g
    innerAngles (toInner g) = ⟨-1-x.a,1-x.b,1-x.d,1-x.c,1-x.e,1-x.f⟩ := by
  dsimp [total] at ht
  ext <;> dsimp [outerAngles,innerAngles,toInner] <;> linarith

/-- The first two exterior secants after the inverse are determined by
the three initial interior vertices V,U,T. All quantities are arc indices. -/
theorem anchor_from_inner (h : Arcs) (ht : total h = 1) :
    let V := h.a
    let U := h.a+h.b
    let T := h.a+h.b+h.c
    let S := T+h.d
    let R := S+h.e
    let g := toOuter h
    g.a = T-U ∧ 1-g.e-g.f = 1-U ∧ 1-g.f = 1+T-U-V ∧
    g.a+g.b = S-U ∧ g.a+g.b+g.c = 1+T-U-R := by
  dsimp [total] at ht
  dsimp [toOuter]
  exact ⟨by ring,by ring,by ring,by ring,by linarith⟩

/-- Ratio transport: both pairs of rays preserve the same quotient K,
therefore the two crossed chords have the same intersection ratio. -/
theorem crossed_ratios (u v s r K : ℝ) (hu : u = K*v) (hs : s = K*r) :
    v*s = u*r := by rw [hu,hs]; ring

/-- A pencil of k secants has k-1 anchors with no later chord, and k-2
anchors with exactly one later chord. Their difference counts its point. -/
theorem last_two_anchor_weight (k : ℕ) (hk : 2 ≤ k) :
    ((k-1 : ℕ) : ℤ) - ((k-2 : ℕ) : ℤ) = 1 := by omega

#print axioms outer_inner_inverse
#print axioms inner_outer_inverse
#print axioms outer_to_inner
#print axioms inner_to_outer
#print axioms angle_transform
#print axioms anchor_from_inner
#print axioms crossed_ratios
#print axioms last_two_anchor_weight

end ElementaryExteriorPencils
