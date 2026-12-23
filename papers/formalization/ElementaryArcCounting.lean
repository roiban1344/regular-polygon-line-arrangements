import Mathlib.Tactic
import Mathlib.Data.Int.Interval
import Mathlib.Data.Nat.Choose.Sum

/-!
# Projective Ceva, arc recovery and interval counts (Paper XV)

The signed-area algebra of §2, the two inverse arc maps of §7.1,
the integer interval of §8 and the final multiplicity weight.
The circle-distance interpretation and catalogue enumeration are separate.
-/

namespace ElementaryArcCounting

/-- In barycentric weights, the three line equations through the vertices
have a nonzero projective solution precisely under signed Ceva's condition. -/
theorem signed_ceva_projective {K : Type*} [Field K]
    (a b c d e f : K) (hb : b ≠ 0) (hd : d ≠ 0) :
    (∃ x y z : K, (x ≠ 0 ∨ y ≠ 0 ∨ z ≠ 0) ∧
      a*y+b*z = 0 ∧ c*z+d*x = 0 ∧ e*x+f*y = 0) ↔
      a*c*e = -(b*d*f) := by
  constructor
  · rintro ⟨x,y,z,hn,h₁,h₂,h₃⟩
    have hy : y ≠ 0 := by
      intro hy
      have hz : z = 0 := by
        rw [hy, mul_zero, zero_add] at h₁
        exact (mul_eq_zero.mp h₁).resolve_left hb
      have hx : x = 0 := by
        rw [hz, mul_zero, zero_add] at h₂
        exact (mul_eq_zero.mp h₂).resolve_left hd
      exact hn.elim (fun h => h hx) (fun h => h.elim (fun h => h hy) (fun h => h hz))
    have h : (a*c*e+b*d*f)*y = 0 := by
      linear_combination c*e*h₁ - b*e*h₂ + b*d*h₃
    exact eq_neg_of_add_eq_zero_left ((mul_eq_zero.mp h).resolve_right hy)
  · intro h
    refine ⟨a*c/(b*d), 1, -a/b, Or.inr (Or.inl one_ne_zero), ?_, ?_, ?_⟩
    · field_simp
      ring
    · field_simp
      ring
    · field_simp
      linear_combination h

/-- Six successive positive arcs, in the order specified in the paper. -/
structure Six (K : Type*) where
  a : K
  b : K
  c : K
  d : K
  e : K
  f : K

variable {K : Type*} [Field K] [CharZero K]

def Six.total (g : Six K) := g.a+g.b+g.c+g.d+g.e+g.f

/-- Interior order A B C D E F; arcs U, X, V, Y, W, Z. -/
def interior (g : Six K) : Six K :=
  ⟨g.c+g.e-g.a, g.e+g.a-g.c, g.a+g.c-g.e,
   1+g.d+g.f-g.b, 1+g.f+g.b-g.d, 1+g.b+g.d-g.f⟩

def recoverInterior (x : Six K) : Six K :=
  ⟨(x.b+x.c)/2, (x.e+x.f)/2-1,
   (x.c+x.a)/2, (x.f+x.d)/2-1,
   (x.a+x.b)/2, (x.d+x.e)/2-1⟩

theorem interior_inverse (g : Six K) : recoverInterior (interior g) = g := by
  cases g
  simp only [interior, recoverInterior, Six.mk.injEq]
  refine ⟨?_,?_,?_,?_,?_,?_⟩ <;> ring

theorem interior_forward (x : Six K) : interior (recoverInterior x) = x := by
  cases x
  simp only [interior, recoverInterior, Six.mk.injEq]
  refine ⟨?_,?_,?_,?_,?_,?_⟩ <;> ring

omit [CharZero K] in
theorem interior_total (g : Six K) (h : g.total = 1) :
    (interior g).total = 4 := by
  dsimp [Six.total, interior] at *
  linear_combination h

/-- Exterior order A B C F E D. -/
def exterior (g : Six K) : Six K :=
  ⟨-g.a-g.c-2*g.d-g.e, g.a+2*g.b+g.c+g.e,
    -g.a-2*g.b-g.c+g.e, -g.a+g.c+2*g.d+g.e,
    g.a-g.c-g.e, g.a+g.c-g.e⟩

def recoverExterior (x : Six K) : Six K :=
  let a := -(x.a+x.d)/2
  let c := (x.f-x.e)/2
  let e := (x.b+x.c)/2
  let b := ((x.b-x.c)/2-a-c)/2
  let d := ((x.d-x.a)/2-c-e)/2
  ⟨a,b,c,d,e,1-a-b-c-d-e⟩

theorem exterior_inverse (g : Six K) (h : g.total = 1) :
    recoverExterior (exterior g) = g := by
  cases g
  simp only [Six.total] at h
  simp only [exterior, recoverExterior, Six.mk.injEq]
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  all_goals ring_nf
  linear_combination -h

theorem exterior_forward (x : Six K) (h : x.total = 0) :
    exterior (recoverExterior x) = x := by
  cases x
  simp only [Six.total] at h
  simp only [exterior, recoverExterior, Six.mk.injEq]
  refine ⟨?_,?_,?_,?_,?_,?_⟩ <;> ring_nf
  all_goals linear_combination (-1/2 : K)*h

omit [CharZero K] in
theorem exterior_total (g : Six K) : (exterior g).total = 0 := by
  dsimp [Six.total, exterior]
  ring

/-- The open six-arc simplex of §7 (in one-turn units). -/
def PositiveArc (g : Six ℚ) : Prop :=
  0 < g.a ∧ 0 < g.b ∧ 0 < g.c ∧ 0 < g.d ∧ 0 < g.e ∧ 0 < g.f ∧ g.total = 1

theorem interior_bounds (g : Six ℚ) (hg : PositiveArc g) :
    let x := interior g
    (-1 < x.a ∧ x.a < 1) ∧ (-1 < x.b ∧ x.b < 1) ∧
    (-1 < x.c ∧ x.c < 1) ∧ (0 < x.d ∧ x.d < 2) ∧
    (0 < x.e ∧ x.e < 2) ∧ (0 < x.f ∧ x.f < 2) := by
  rcases hg with ⟨ha,hb,hc,hd,he,hf,hs⟩
  dsimp [Six.total] at hs
  dsimp [interior]
  refine ⟨⟨?_,?_⟩,⟨?_,?_⟩,⟨?_,?_⟩,⟨?_,?_⟩,⟨?_,?_⟩,⟨?_,?_⟩⟩ <;> linarith

theorem exterior_bounds (g : Six ℚ) (hg : PositiveArc g) :
    let x := exterior g
    (-2 < x.a ∧ x.a < 0) ∧ (0 < x.b ∧ x.b < 2) ∧
    (-2 < x.c ∧ x.c < 1) ∧ (-1 < x.d ∧ x.d < 2) ∧
    (-1 < x.e ∧ x.e < 1) ∧ (-1 < x.f ∧ x.f < 1) := by
  rcases hg with ⟨ha,hb,hc,hd,he,hf,hs⟩
  dsimp [Six.total] at hs
  dsimp [exterior]
  refine ⟨⟨?_,?_⟩,⟨?_,?_⟩,⟨?_,?_⟩,⟨?_,?_⟩,⟨?_,?_⟩,⟨?_,?_⟩⟩ <;> linarith

/-- Bezout normalization makes an integer arc list equivalent to an
integer line parameter and an integral scaled base point (§8). -/
theorem integral_line_parameter {ι : Type*} [Fintype ι]
    (u v : ι → ℤ) (b : ι → ℚ) (n : ℕ) (t : ℚ)
    (huv : ∑ i, (u i : ℚ) * (v i : ℚ) = 1)
    (hub : ∑ i, (u i : ℚ) * b i = 0) :
    (∀ i, ∃ k : ℤ, (n : ℚ)*b i+t*(v i : ℚ) = k) ↔
      (∃ k : ℤ, t = k) ∧ (∀ i, ∃ k : ℤ, (n : ℚ)*b i = k) := by
  classical
  constructor
  · intro h
    choose k hk using h
    have hsum : t = (∑ i, u i * k i : ℤ) := by
      calc
        t = (n : ℚ) * (∑ i, (u i : ℚ) * b i) +
            t * (∑ i, (u i : ℚ) * (v i : ℚ)) := by rw [hub, huv]; ring
        _ = ∑ i, (u i : ℚ) * ((n : ℚ)*b i+t*(v i : ℚ)) := by
          simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
          apply Finset.sum_congr rfl
          intro i _
          ring
        _ = _ := by simp [hk, Int.cast_sum]
    refine ⟨⟨_, hsum⟩, ?_⟩
    intro i
    refine ⟨k i - (∑ j, u j*k j)*v i, ?_⟩
    rw [hsum] at hk
    push_cast at hk ⊢
    linear_combination hk i
  · rintro ⟨⟨k,hk⟩,h⟩ i
    obtain ⟨m,hm⟩ := h i
    refine ⟨m+k*v i, ?_⟩
    push_cast
    rw [hm,hk]

theorem open_interval_membership (a b : ℚ) (z : ℤ) :
    z ∈ Finset.Ioo ⌊a⌋ ⌈b⌉ ↔ a < (z : ℚ) ∧ (z : ℚ) < b := by
  simp only [Finset.mem_Ioo, Int.floor_lt, Int.lt_ceil]

theorem open_interval_count (a b : ℚ) :
    (Finset.Ioo ⌊a⌋ ⌈b⌉).card = (⌈b⌉ - ⌊a⌋ - 1).toNat :=
  Int.card_Ioo _ _

/-- Exact finite search interval for an integer even shift of a fixed
angle or of the offset between two parameter slots. -/
theorem even_shift_membership (a lo hi : ℚ) (k : ℤ) :
    lo < a+2*(k:ℚ) ∧ a+2*(k:ℚ) < hi ↔
      k ∈ Finset.Ioo ⌊(lo-a)/2⌋ ⌈(hi-a)/2⌉ := by
  rw [open_interval_membership]
  constructor <;> intro h <;> constructor <;> linarith [h.1,h.2]

/-- Once the geometric maximum of seven is established, each noncentral
intersection contributes exactly one to the alternating subset count. -/
theorem point_weight (k : ℕ) (hk : 2 ≤ k) (h7 : k ≤ 7) :
    ∑ j ∈ Finset.Icc 2 7, (-1 : ℤ)^j * (j-1 : ℕ) * (k.choose j : ℤ) = 1 := by
  interval_cases k <;> decide

#print axioms signed_ceva_projective
#print axioms interior_inverse
#print axioms exterior_inverse
#print axioms interior_forward
#print axioms exterior_forward
#print axioms integral_line_parameter
#print axioms open_interval_count
#print axioms interior_bounds
#print axioms exterior_bounds
#print axioms even_shift_membership
#print axioms point_weight

end ElementaryArcCounting
