import Mathlib.Tactic
import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
import RotationChainsPrimeAvoidance

/-!
# Rigidity under doubling and tripling

The algebra of two triples of rotations whose products, and whose products
of `(1 - u)`, coincide. The geometry of regular polygons and preservation of
integer polynomial relations under powers coprime to the order are separate
lemmas. No classification of vanishing sums is used here.
-/

namespace TripleChordRigidity

open Polynomial

variable {F : Type*} [Field F]

structure Triple (F : Type*) where
  x : F
  y : F
  z : F

namespace Triple

def total (a : Triple F) : F := a.x + a.y + a.z

def pairs (a : Triple F) : F := a.x * a.y + a.y * a.z + a.z * a.x

def prod (a : Triple F) : F := a.x * a.y * a.z

def chord (a : Triple F) : F := (1 - a.x) * (1 - a.y) * (1 - a.z)

def power (a : Triple F) (n : ℕ) : Triple F := ⟨a.x ^ n, a.y ^ n, a.z ^ n⟩

theorem chord_expand (a : Triple F) :
    a.chord = 1 - a.total + a.pairs - a.prod := by
  unfold chord total pairs prod
  ring

theorem prod_power (a : Triple F) (n : ℕ) : (a.power n).prod = a.prod ^ n := by
  simp [power, prod, mul_pow]

theorem total_sq (a : Triple F) :
    (a.power 2).total = a.total ^ 2 - 2 * a.pairs := by
  unfold power total pairs
  ring

theorem pairs_sq (a : Triple F) :
    (a.power 2).pairs = a.pairs ^ 2 - 2 * a.prod * a.total := by
  unfold power pairs prod total
  ring

theorem total_cube (a : Triple F) :
    (a.power 3).total = a.total ^ 3 - 3 * a.total * a.pairs + 3 * a.prod := by
  unfold power total pairs prod
  ring

theorem pairs_cube (a : Triple F) :
    (a.power 3).pairs = a.pairs ^ 3 - 3 * a.prod * a.total * a.pairs + 3 * a.prod ^ 2 := by
  unfold power pairs prod total
  ring

theorem pair_factor (a : Triple F) :
    (a.x + a.y) * (a.y + a.z) * (a.z + a.x) = a.total * a.pairs - a.prod := by
  unfold total pairs prod
  ring

def sameCoefficients (a b : Triple F) : Prop :=
  a.total = b.total ∧ a.pairs = b.pairs ∧ a.prod = b.prod

/-- Coefficients of the monic cubic determine the multiset of three roots. -/
theorem same_coefficients_perm (a b : Triple F) (h : a.sameCoefficients b) :
    [a.x, a.y, a.z].Perm [b.x, b.y, b.z] := by
  rcases a with ⟨a₁,a₂,a₃⟩
  rcases b with ⟨b₁,b₂,b₃⟩
  rcases h with ⟨hs,hp,ht⟩
  simp only [total, pairs, prod] at hs hp ht ⊢
  have hroot : (a₁-b₁)*(a₁-b₂)*(a₁-b₃) = 0 := by
    linear_combination a₁^2 * hs - a₁ * hp + ht
  have finish (c₁ c₂ c₃ : F)
      (h₁ : a₁ = c₁) (h₂ : a₁ + a₂ + a₃ = c₁ + c₂ + c₃)
      (h₃ : a₁*a₂+a₂*a₃+a₃*a₁ = c₁*c₂+c₂*c₃+c₃*c₁) :
      [a₁,a₂,a₃].Perm [c₁,c₂,c₃] := by
    have hsum : a₂+a₃=c₂+c₃ := by linear_combination h₂ - h₁
    have hprod : a₂*a₃=c₂*c₃ := by
      linear_combination h₃ - a₁*hsum - (c₂+c₃)*h₁
    have hfac : (a₂-c₂)*(a₂-c₃)=0 := by
      linear_combination a₂*hsum-hprod
    rcases mul_eq_zero.mp hfac with hh | hh
    · have ha₂ : a₂=c₂ := sub_eq_zero.mp hh
      have ha₃ : a₃=c₃ := by linear_combination hsum-ha₂
      simp [h₁,ha₂,ha₃]
    · have ha₂ : a₂=c₃ := sub_eq_zero.mp hh
      have ha₃ : a₃=c₂ := by linear_combination hsum-ha₂
      rw [h₁,ha₂,ha₃]
      exact List.Perm.cons _ (List.Perm.swap _ _ [])
  rcases mul_eq_zero.mp hroot with hh | hh
  · rcases mul_eq_zero.mp hh with hh | hh
    · exact finish b₁ b₂ b₃ (sub_eq_zero.mp hh) hs hp
    · have h₂ : a₁+a₂+a₃=b₂+b₁+b₃ := by linear_combination hs
      have h₃ : a₁*a₂+a₂*a₃+a₃*a₁=b₂*b₁+b₁*b₃+b₃*b₂ := by linear_combination hp
      exact (finish b₂ b₁ b₃ (sub_eq_zero.mp hh) h₂ h₃).trans (List.Perm.swap _ _ _)
  · have h₂ : a₁+a₂+a₃=b₃+b₁+b₂ := by linear_combination hs
    have h₃ : a₁*a₂+a₂*a₃+a₃*a₁=b₃*b₁+b₁*b₂+b₂*b₃ := by linear_combination hp
    exact (finish b₃ b₁ b₂ (sub_eq_zero.mp hh) h₂ h₃).trans
      ((List.Perm.swap _ _ _).trans (List.Perm.cons _ (List.Perm.swap _ _ [])))

end Triple

/-- The first two comparisons are identities in the elementary symmetric
polynomials, written using `k = total - pairs` and `t = prod`. -/
theorem square_factor (a c k t : F) :
    (a^2 - 2*(a-k) - ((a-k)^2 - 2*t*a)) -
      (c^2 - 2*(c-k) - ((c-k)^2 - 2*t*c)) =
        -2*(a-c)*(1-t-k) := by ring

theorem cube_factor (a c k t : F) :
    (a^3 - 3*a*(a-k) + 3*t - ((a-k)^3 - 3*t*a*(a-k) + 3*t^2)) -
      (c^3 - 3*c*(c-k) + 3*t - ((c-k)^3 - 3*t*c*(c-k) + 3*t^2)) =
        -3*(a-c)*(a+c-k)*(1-t-k) := by ring

variable [CharZero F]

/-- Equality of the chord products at power 1 and 2 implies equality of
all three elementary symmetric polynomials. -/
theorem doubling (u v : Triple F) (ht : u.prod = v.prod)
    (h : u.chord = v.chord) (hn : u.chord ≠ 0)
    (h2 : (u.power 2).chord = (v.power 2).chord) : u.sameCoefficients v := by
  have hk : u.total - u.pairs = v.total - v.pairs := by
    rw [Triple.chord_expand, Triple.chord_expand] at h
    linear_combination -h-ht
  let k := u.total-u.pairs
  let t := u.prod
  have hpu : u.pairs = u.total-k := by dsimp [k]; ring
  have hpv : v.pairs = v.total-k := by dsimp [k]; linear_combination hk
  have hne : 1-t-k ≠ 0 := by
    intro hz
    apply hn
    rw [Triple.chord_expand]
    dsimp [t,k] at hz
    linear_combination hz
  rw [Triple.chord_expand,Triple.chord_expand,Triple.total_sq,Triple.total_sq,
      Triple.pairs_sq,Triple.pairs_sq,Triple.prod_power,Triple.prod_power, ← ht,
      hpu,hpv] at h2
  have hh : -2*(u.total-v.total)*(1-t-k)=0 := by
    rw [← square_factor]
    dsimp [t]
    linear_combination -h2
  have hsum : u.total=v.total := by
    rcases mul_eq_zero.mp hh with hh | hh
    · rcases mul_eq_zero.mp hh with hn2 | hd
      · norm_num at hn2
      · exact sub_eq_zero.mp hd
    · exact (hne hh).elim
  exact ⟨hsum, by linear_combination hsum-hk, ht⟩

/-- Equality at power 1 and 3 leaves just two possible relations between the
first and second elementary symmetric polynomials. -/
theorem tripling (u v : Triple F) (ht : u.prod = v.prod)
    (h : u.chord = v.chord) (hn : u.chord ≠ 0)
    (h3 : (u.power 3).chord = (v.power 3).chord) :
    u.sameCoefficients v ∨ (v.total = -u.pairs ∧ v.pairs = -u.total) := by
  have hk : u.total - u.pairs = v.total - v.pairs := by
    rw [Triple.chord_expand, Triple.chord_expand] at h
    linear_combination -h-ht
  let k := u.total-u.pairs
  let t := u.prod
  have hpu : u.pairs = u.total-k := by dsimp [k]; ring
  have hpv : v.pairs = v.total-k := by dsimp [k]; linear_combination hk
  have hne : 1-t-k ≠ 0 := by
    intro hz
    apply hn
    rw [Triple.chord_expand]
    dsimp [t,k] at hz
    linear_combination hz
  rw [Triple.chord_expand,Triple.chord_expand,Triple.total_cube,Triple.total_cube,
      Triple.pairs_cube,Triple.pairs_cube,Triple.prod_power,Triple.prod_power, ← ht,
      hpu,hpv] at h3
  have hh : -3*(u.total-v.total)*(u.total+v.total-k)*(1-t-k)=0 := by
    rw [← cube_factor]
    dsimp [t]
    linear_combination -h3
  rcases mul_eq_zero.mp hh with hh | hh
  · rcases mul_eq_zero.mp hh with hh | hh
    · rcases mul_eq_zero.mp hh with hn3 | hd
      · norm_num at hn3
      · have hs : u.total=v.total := sub_eq_zero.mp hd
        exact Or.inl ⟨hs,by linear_combination hs-hk,ht⟩
    · apply Or.inr
      dsimp [k] at hh
      exact ⟨by linear_combination hh, by linear_combination hh+hk⟩
  · exact (hne hh).elim

/-- When the two non-equal cases persist after cubing, the common product is
`-1` or each triple contains an opposite pair. -/
theorem two_triplings (u v : Triple F) (ht : u.prod = v.prod)
    (hvu : v.total = -u.pairs) (hvp : v.pairs = -u.total)
    (h3 : (v.power 3).total = -(u.power 3).pairs) :
    u.prod = -1 ∨ (u.total*u.pairs = u.prod ∧ v.total*v.pairs = v.prod) := by
  rw [Triple.total_cube, Triple.pairs_cube, hvu, hvp, ← ht] at h3
  have h : (3:F)*(1+u.prod)*(u.prod-u.total*u.pairs)=0 := by linear_combination h3
  rcases mul_eq_zero.mp h with h | h
  · rcases mul_eq_zero.mp h with h | h
    · norm_num at h
    · exact Or.inl (by linear_combination h)
  · have he : u.total*u.pairs=u.prod := by linear_combination -h
    exact Or.inr ⟨he,by rw [hvu,hvp,← ht]; linear_combination he⟩

/-- Cubing twice yields the three cases used in the geometric proof. The
power-injectivity premise is automatic for triples of nth rotations with
`3 ∤ n`: the map sending a rotation to its cube is injective. -/
theorem cubic_classification (u v : Triple F) (ht : u.prod = v.prod)
    (h : u.chord = v.chord) (hn : u.chord ≠ 0)
    (h3 : (u.power 3).chord = (v.power 3).chord)
    (hn3 : (u.power 3).chord ≠ 0)
    (h9 : ((u.power 3).power 3).chord = ((v.power 3).power 3).chord)
    (hinj : (u.power 3).sameCoefficients (v.power 3) → u.sameCoefficients v) :
    u.sameCoefficients v ∨
      (v.total = -u.pairs ∧ v.pairs = -u.total ∧
        (u.prod = -1 ∨ (u.total * u.pairs = u.prod ∧ v.total * v.pairs = v.prod))) := by
  rcases tripling u v ht h hn h3 with he | ⟨hs,hp⟩
  · exact Or.inl he
  · have ht3 : (u.power 3).prod = (v.power 3).prod := by
      simp only [Triple.prod_power, ht]
    rcases tripling (u.power 3) (v.power 3) ht3 h3 hn3 h9 with he | ⟨hs3,_⟩
    · exact Or.inl (hinj he)
    · exact Or.inr ⟨hs,hp,two_triplings u v ht hs hp hs3⟩

omit [CharZero F] in
/-- The opposite-pair conclusion is a direct factorization. -/
theorem contains_opposite_pair (u : Triple F) (h : u.total*u.pairs = u.prod) :
    u.x + u.y = 0 ∨ u.y + u.z = 0 ∨ u.z + u.x = 0 := by
  have he : (u.x+u.y)*(u.y+u.z)*(u.z+u.x)=0 := by
    rw [Triple.pair_factor,h,sub_self]
  rcases mul_eq_zero.mp he with h' | h'
  · exact (mul_eq_zero.mp h').imp_right Or.inl
  · exact Or.inr (Or.inr h')

/-- Comparing the second through fifth powers of the two shifts suffices
for the exceptional two six-edge blocks in a reflection-stable relation. -/
theorem two_shifts (r t : F) (h2 : r^2 = -1 ∨ t^2 = 1)
    (h3 : r^3 = -1 ∨ t^3 = 1) (h4 : r^4 = -1 ∨ t^4 = 1)
    (h5 : r^5 = -1 ∨ t^5 = 1) : t = 1 ∨ (r = -1 ∧ t = -1) := by
  rcases h2 with h2 | h2
  · have ht3 : t^3=1 := by
      rcases h3 with h3 | h3
      · have hr : r=1 := by linear_combination r*h2-h3
        rw [hr] at h2
        norm_num at h2
      · exact h3
    have ht4 : t^4=1 := by
      rcases h4 with h4 | h4
      · have hh : r^4=1 := by calc
          r^4=(r^2)^2 := by ring
          _=1 := by rw [h2]; norm_num
        rw [hh] at h4
        norm_num at h4
      · exact h4
    exact Or.inl (by linear_combination ht4-t*ht3)
  · have hfac : (t-1)*(t+1)=0 := by linear_combination h2
    rcases mul_eq_zero.mp hfac with hpos | hneg
    · exact Or.inl (sub_eq_zero.mp hpos)
    · have ht : t=-1 := by linear_combination hneg
      have hr3 : r^3=-1 := by
        rcases h3 with h | h
        · exact h
        · rw [ht] at h; norm_num at h
      have hr5 : r^5=-1 := by
        rcases h5 with h | h
        · exact h
        · rw [ht] at h; norm_num at h
      have hr2 : r^2=1 := by linear_combination r^2*hr3-hr5
      have hr : r=-1 := by linear_combination hr3-r*hr2
      exact Or.inr ⟨hr,ht⟩

/-- Translate an integer polynomial into a signed cyclic chain. The prime-avoidance
proof preserves its zero endpoint under every coprime direction substitution. -/
theorem rotation_substitution {z : F} {n m : ℕ} (hn : 0 < n)
    (hz : IsPrimitiveRoot z n) (hm : Nat.Coprime m n) (f : ℤ[X])
    (h : Polynomial.aeval z f = 0) : Polynomial.aeval (z ^ m) f = 0 := by
  have : NeZero n := ⟨hn.ne'⟩
  let G := Multiplicative (ZMod n)
  let u : RotationChains.Chain G :=
    MonoidAlgebra.single (Multiplicative.ofAdd (1 : ZMod n)) 1
  let E := RotationChains.evaluate (RotationChains.cyclicRotation z hz.pow_eq_one)
  let x := Polynomial.aeval u f
  have hu : E u = z := by
    simpa [E, u] using RotationChains.cyclicRotation_natCast hz.pow_eq_one 1
  have hx : E x = 0 := by
    have he := Polynomial.aeval_algHom_apply E.toIntAlgHom u f
    change Polynomial.aeval (E u) f = E x at he
    rwa [hu, h, eq_comm] at he
  have hm' : m.Coprime (Fintype.card G) := by simpa [G] using hm
  have hs := RotationChains.substitution_closed_prime_avoidance E m hm' x hx
  have hstep : RotationChains.substitute m u = u^m := by
    simp [u, MonoidAlgebra.single_pow]
  let T := (E.comp (RotationChains.substitute m)).toIntAlgHom
  have hT : T u = z^m := by
    change E (RotationChains.substitute m u) = z^m
    rw [hstep, map_pow, hu]
  have he := Polynomial.aeval_algHom_apply T u f
  rw [hT] at he
  exact he.trans hs

/-- Conversely, permuting the three elements preserves their coefficients. -/
theorem coefficients_of_perm (a b : Triple F)
    (h : [a.x,a.y,a.z].Perm [b.x,b.y,b.z]) : a.sameCoefficients b := by
  have hs : a.total = b.total := by
    simpa [Triple.total,add_assoc] using h.sum_eq
  have ht : a.prod = b.prod := by
    simpa [Triple.prod,mul_assoc] using h.prod_eq
  have hsq : (a.power 2).total = (b.power 2).total := by
    simpa [Triple.power,Triple.total,add_assoc] using (h.map (fun x => x^2)).sum_eq
  rw [Triple.total_sq,Triple.total_sq,hs] at hsq
  exact ⟨hs,by linear_combination -(1/2:F)*hsq,ht⟩

/-- Only the integer arc labels occur in the polynomial. -/
def fromExponents {n : ℕ} (z : F) (a : Triple (Fin n)) : Triple F :=
  ⟨z ^ a.x.val,z ^ a.y.val,z ^ a.z.val⟩

noncomputable def chordPolynomial {n : ℕ} (a : Triple (Fin n)) : ℤ[X] :=
  (1-X^a.x.val)*(1-X^a.y.val)*(1-X^a.z.val)

omit [CharZero F] in
theorem eval_chordPolynomial {n : ℕ} (z : F) (a : Triple (Fin n)) :
    aeval z (chordPolynomial a) = (fromExponents z a).chord := by
  simp [chordPolynomial,fromExponents,Triple.chord]

omit [CharZero F] in
theorem power_fromExponents {n : ℕ} (z : F) (a : Triple (Fin n)) (m : ℕ) :
    (fromExponents z a).power m = fromExponents (z^m) a := by
  rcases a with ⟨a,b,c⟩
  simp only [fromExponents,Triple.power,← pow_mul]
  congr 1 <;> rw [Nat.mul_comm]

/-- The chord-product equality survives multiplying the arc labels by any
unit of the rotation group. -/
theorem chord_power {n m : ℕ} {z : F} (hn : 0<n) (hz : IsPrimitiveRoot z n)
    (hm : Nat.Coprime m n) (a b : Triple (Fin n))
    (h : (fromExponents z a).chord = (fromExponents z b).chord) :
    ((fromExponents z a).power m).chord = ((fromExponents z b).power m).chord := by
  have he : aeval z (chordPolynomial a-chordPolynomial b)=0 := by
    rw [map_sub,eval_chordPolynomial,eval_chordPolynomial,h,sub_self]
  have he' := rotation_substitution hn hz hm _ he
  rw [map_sub,eval_chordPolynomial,eval_chordPolynomial] at he'
  rw [power_fromExponents,power_fromExponents]
  exact sub_eq_zero.mp he'

/-- For an odd rotation order, doubling proves complete coefficient rigidity. -/
theorem odd_order_rigidity {n : ℕ} {z : F} (hn : 0<n) (hz : IsPrimitiveRoot z n)
    (hm : Nat.Coprime 2 n) (a b : Triple (Fin n))
    (ht : (fromExponents z a).prod = (fromExponents z b).prod)
    (h : (fromExponents z a).chord = (fromExponents z b).chord)
    (hnz : (fromExponents z a).chord ≠ 0) :
    (fromExponents z a).sameCoefficients (fromExponents z b) :=
  doubling _ _ ht h hnz (chord_power hn hz hm a b h)

/-- For order coprime to three, the cube comparison can be iterated. This is
the algebraic form of the generic geometric classification theorem. -/
theorem coprime_three_rigidity {n : ℕ} {z : F} (hn : 0<n)
    (hz : IsPrimitiveRoot z n) (hm : Nat.Coprime 3 n) (a b : Triple (Fin n))
    (ht : (fromExponents z a).prod = (fromExponents z b).prod)
    (h : (fromExponents z a).chord = (fromExponents z b).chord)
    (hnz : (fromExponents z a).chord ≠ 0)
    (hnz3 : ((fromExponents z a).power 3).chord ≠ 0) :
    let u := fromExponents z a
    let v := fromExponents z b
    u.sameCoefficients v ∨ (v.total = -u.pairs ∧ v.pairs = -u.total ∧
      (u.prod = -1 ∨ (u.total*u.pairs = u.prod ∧ v.total*v.pairs = v.prod))) := by
  have h3 := chord_power hn hz hm a b h
  have hz3 := hz.pow_of_coprime 3 hm
  have h3' := h3
  rw [power_fromExponents,power_fromExponents] at h3'
  have h9 := chord_power hn hz3 hm a b h3'
  rw [← power_fromExponents,← power_fromExponents] at h9
  apply cubic_classification _ _ ht h hnz h3 hnz3 h9
  intro hc
  have hp := Triple.same_coefficients_perm _ _ hc
  rw [power_fromExponents,power_fromExponents] at hp
  have hinj : Function.Injective (fun i : Fin n => (z^3)^i.val) := by
    intro i j he
    exact Fin.ext (hz3.pow_inj i.isLt j.isLt he)
  have hp' : ([a.x,a.y,a.z].map (fun i => (z^3)^i.val)).Perm
      ([b.x,b.y,b.z].map (fun i => (z^3)^i.val)) := by simpa [fromExponents] using hp
  have he := (List.map_perm_map_iff hinj).mp hp'
  apply coefficients_of_perm
  simpa [fromExponents] using he.map (fun i => z^i.val)

#print axioms Triple.same_coefficients_perm
#print axioms doubling
#print axioms tripling
#print axioms two_triplings
#print axioms cubic_classification
#print axioms contains_opposite_pair
#print axioms rotation_substitution
#print axioms two_shifts
#print axioms odd_order_rigidity
#print axioms coprime_three_rigidity

end TripleChordRigidity
