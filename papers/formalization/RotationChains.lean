import Mathlib.Tactic
import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.LinearAlgebra.Finsupp.VectorSpace
import Mathlib.Algebra.Module.Projective
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.GroupTheory.OrderOfElement

/-!
# Closed chains and coprime direction substitution

Formalization of the cyclic-averaging proof of direction substitution used in Paper XV.
The coefficients are integer step counts. The finite group indexes directions;
monoid-algebra multiplication is cyclic convolution. The proof uses an integer
linear retraction, averaging over the group, and reduction modulo a prime.
-/

namespace RotationChains

open MonoidAlgebra
open scoped BigOperators

variable {G : Type*} [CommGroup G] [Fintype G]

abbrev Chain (G : Type*) := MonoidAlgebra ℤ G

/-- Replace the direction of every step `g` by `g^m`. -/
noncomputable def substitute (m : ℕ) : Chain G →+* Chain G :=
  MonoidAlgebra.mapDomainRingHom ℤ (powMonoidHom m)

/-- Reduce the integer counts modulo `p`. -/
noncomputable def reduce (p : ℕ) : Chain G →+* MonoidAlgebra (ZMod p) G :=
  MonoidAlgebra.mapRingHom G (Int.castRingHom (ZMod p))

section Retraction

variable {K : Type*} [Field K] [CharZero K]

/-- Integer retraction onto the closed chains, using that the image is a
finitely generated torsion-free abelian group. -/
theorem exists_retraction (φ : Chain G →+* K) :
    ∃ P : Chain G →ₗ[ℤ] Chain G,
      (∀ x, φ (P x) = 0) ∧ (∀ x, φ x = 0 → P x = x) := by
  classical
  let f : Chain G →ₗ[ℤ] K := φ.toAddMonoidHom.toIntLinearMap
  let : Module.Finite ℤ (Chain G) := by
    exact Module.Finite.of_surjective (MonoidAlgebra.coeffLinearEquiv ℤ).symm.toLinearMap
      (MonoidAlgebra.coeffLinearEquiv ℤ).symm.surjective
  let : Module.Finite ℤ f.range := Module.Finite.range f
  let : Module.Free ℤ f.range := inferInstance
  obtain ⟨s, hs⟩ := f.rangeRestrict.exists_rightInverse_of_surjective f.range_rangeRestrict
  let P : Chain G →ₗ[ℤ] Chain G := LinearMap.id - s.comp f.rangeRestrict
  have hsplit (x : Chain G) : f (s (f.rangeRestrict x)) = f x := by
    have h := DFunLike.congr_fun hs (f.rangeRestrict x)
    exact congrArg Subtype.val h
  refine ⟨P, ?_, ?_⟩
  · intro x
    change φ (x - s (f.rangeRestrict x)) = 0
    rw [map_sub]
    change f x - f (s (f.rangeRestrict x)) = 0
    rw [hsplit, sub_self]
  · intro x hx
    have hf : f.rangeRestrict x = 0 := by
      apply Subtype.ext
      exact hx
    change x - s (f.rangeRestrict x) = x
    rw [hf, map_zero, sub_zero]

end Retraction

/-- A single step in direction `g`. -/
noncomputable def step (g : G) : Chain G := MonoidAlgebra.of ℤ G g

omit [Fintype G] in
@[simp] theorem step_mul (g h : G) : step (g*h) = step g * step h :=
  map_mul (MonoidAlgebra.of ℤ G) g h

omit [Fintype G] in
@[simp] theorem step_one : step (1 : G) = 1 := map_one (MonoidAlgebra.of ℤ G)

/-- Average a retraction conjugated by all directional shifts. -/
noncomputable def average (P : Chain G →ₗ[ℤ] Chain G) (x : Chain G) : Chain G :=
  ∑ g : G, step g⁻¹ * P (step g * x)

theorem average_shift (P : Chain G →ₗ[ℤ] Chain G) (g : G) (x : Chain G) :
    average P (step g * x) = step g * average P x := by
  classical
  rw [average, average, Finset.mul_sum]
  apply Fintype.sum_equiv (Equiv.mulRight g)
  intro h
  change step h⁻¹ * P (step h * (step g * x)) =
    step g * (step (h*g)⁻¹ * P (step (h*g) * x))
  rw [← mul_assoc (step h) (step g) x, ← step_mul]
  rw [← mul_assoc, ← step_mul]
  simp

/-- The averaged map is convolution with its value on the identity direction. -/
theorem average_eq_mul (P : Chain G →ₗ[ℤ] Chain G) (x : Chain G) :
    average P x = average P 1 * x := by
  induction x using MonoidAlgebra.induction_on with
  | of g =>
    change average P (step g) = average P 1 * step g
    simpa [mul_comm] using average_shift P g 1
  | add x y hx hy =>
    simp only [average, mul_add, map_add, Finset.sum_add_distrib] at hx hy ⊢
    rw [hx, hy]
  | smul r x hx =>
    simp only [average, mul_smul_comm, map_smul, ← Finset.smul_sum] at hx ⊢
    rw [hx]

section AveragingKernel

variable {K : Type*} [Field K] [CharZero K]

omit [CharZero K] in
theorem average_closed (φ : Chain G →+* K) (P : Chain G →ₗ[ℤ] Chain G)
    (hP : ∀ x, φ (P x) = 0) (x : Chain G) : φ (average P x) = 0 := by
  classical
  simp [average,hP]

omit [CharZero K] in
theorem average_on_closed (φ : Chain G →+* K) (P : Chain G →ₗ[ℤ] Chain G)
    (hP : ∀ x, φ x = 0 → P x = x) (x : Chain G) (hx : φ x=0) :
    average P x = (Fintype.card G : Chain G)*x := by
  classical
  have hg (g : G) : step g⁻¹ * P (step g * x) = x := by
    rw [hP _ (by simp [hx]), ← mul_assoc, ← step_mul, inv_mul_cancel, step_one, one_mul]
  simp [average,hg,nsmul_eq_mul]

end AveragingKernel

section PrimeCounting

variable (p : ℕ) [Fact p.Prime]

omit [Fintype G] in
/-- The p-fold convolution counts p-tuples modulo p. -/
theorem reduce_substitute (x : Chain G) :
    reduce p (substitute p x) = (reduce p x)^p := by
  classical
  have : CharP (MonoidAlgebra (ZMod p) G) p :=
    charP_of_injective_ringHom
      (f := MonoidAlgebra.singleOneRingHom) (by
        intro a b h
        simpa [MonoidAlgebra.singleOneRingHom] using
          congrArg (fun c : MonoidAlgebra (ZMod p) G => c.coeff 1) h) p
  let f : Chain G →+* MonoidAlgebra (ZMod p) G := (reduce p).comp (substitute p)
  let g : Chain G →+* MonoidAlgebra (ZMod p) G :=
    (frobenius _ p).comp (reduce p)
  have he : f = g := by
    apply MonoidAlgebra.ringHom_ext
    · intro a
      change f (a : Chain G) = g (a : Chain G)
      simp only [map_intCast]
    · intro m
      simp [f,g,reduce,substitute,frobenius_def]
  exact DFunLike.congr_fun he x

/-- A chain reducing to zero modulo m is an integer multiple of m. -/
theorem dvd_of_reduce_zero {m : ℕ} (x : Chain G) (h : reduce m x = 0) :
    (m : Chain G) ∣ x := by
  classical
  let y : Chain G := MonoidAlgebra.ofCoeff <|
    Finsupp.equivFunOnFinite.symm (fun g => x.coeff g / (m:ℤ))
  refine ⟨y, MonoidAlgebra.ext ?_⟩
  ext g
  have hcoeff : (x.coeff g : ZMod m)=0 := by
    simpa [reduce] using congrArg (fun c => c.coeff g) h
  have hd := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hcoeff
  rw [← nsmul_eq_mul, MonoidAlgebra.coeff_smul_apply, nsmul_eq_mul]
  change x.coeff g = (m:ℤ)*(x.coeff g/(m:ℤ))
  exact (Int.mul_ediv_cancel' hd).symm

omit [Fintype G] in
/-- Coefficient-level separation of the powers of a prime. -/
theorem zero_of_all_pow_dvd (x : Chain G)
    (h : ∀ k : ℕ, (p : Chain G)^k ∣ x) : x=0 := by
  classical
  apply MonoidAlgebra.ext
  ext g
  by_contra hne
  have hne' : x.coeff g ≠ 0 := by simpa using hne
  let k := (x.coeff g).natAbs
  obtain ⟨y,hy⟩ := h k
  have hd : ((p:ℤ)^k) ∣ x.coeff g := by
    refine ⟨y.coeff g, ?_⟩
    rw [hy, ← Nat.cast_pow, ← nsmul_eq_mul, MonoidAlgebra.coeff_smul_apply, nsmul_eq_mul]
    norm_cast
  have hnat : p^k ∣ k := by
    simpa [k,Int.natAbs_pow] using (Int.natAbs_dvd_natAbs).mpr hd
  have hk : 0<k := Int.natAbs_pos.mpr hne'
  exact (Nat.lt_pow_self (Fact.out : Nat.Prime p).one_lt).not_ge (Nat.le_of_dvd hk hnat)

/-- Two scaled convolution idempotents congruent modulo a prime coprime to
its scale are equal, by repeated divisibility of their cubic difference. -/
theorem scaled_idempotents_eq {a b : Chain G} {n : ℕ} (hc : p.Coprime n)
    (ha : a*a=(n:Chain G)*a) (hb : b*b=(n:Chain G)*b)
    (hr : reduce p a=reduce p b) : a=b := by
  let h := b-a
  have hdiv : (p : Chain G) ∣ h := dvd_of_reduce_zero h (by simp [h,hr])
  have hcubic : h^3=(n:Chain G)^2*h := by
    dsimp [h]
    linear_combination (b+(n:Chain G)-3*a)*hb - (a+(n:Chain G)-3*b)*ha
  have hc' : IsCoprime (p:Chain G) (n:Chain G) := by
    simpa using (hc.isCoprime.map (Int.castRingHom (Chain G)))
  have hall (k : ℕ) : (p:Chain G)^k ∣ h := by
    induction k with
    | zero => simp
    | succ k ih =>
      cases k with
      | zero => simpa using hdiv
      | succ k =>
        have hpow : (p:Chain G)^((k+1)*3) ∣ h^3 := by
          rw [pow_mul]
          exact pow_dvd_pow_of_dvd ih 3
        have hd : (p:Chain G)^(k+2) ∣ h^3 :=
          dvd_trans (pow_dvd_pow _ (by omega)) hpow
        rw [hcubic] at hd
        exact (hc'.pow (m:=k+2) (n:=2)).dvd_of_dvd_mul_left hd
  have hz : h=0 := zero_of_all_pow_dvd p h hall
  exact (sub_eq_zero.mp hz).symm

end PrimeCounting

section DirectionSubstitution

variable {K : Type*} [Field K] [CharZero K]

omit [Fintype G] in
private theorem scaled_idempotent_pow (a : Chain G) (n : ℕ)
    (ha : a*a=(n:Chain G)*a) (k : ℕ) :
    a^(k+1) = (n:Chain G)^k*a := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, ih, mul_assoc, ha, ← mul_assoc, ← pow_succ]

/-- Coprime prime multiplication preserves every integer relation among directions. -/
theorem prime_substitution_closed (φ : Chain G →+* K)
    (p : ℕ) [Fact p.Prime] (hcp : p.Coprime (Fintype.card G))
    (x : Chain G) (hx : φ x = 0) : φ (substitute p x) = 0 := by
  obtain ⟨P,hP,hfix⟩ := exists_retraction φ
  let a := average P 1
  let b := substitute p a
  have ha_closed : φ a = 0 := average_closed φ P hP 1
  have ha : a*a=(Fintype.card G:Chain G)*a := calc
    a*a = average P a := (average_eq_mul P a).symm
    _ = _ := average_on_closed φ P hfix a ha_closed
  have hb : b*b=(Fintype.card G:Chain G)*b := by
    simpa only [b, map_mul, map_natCast] using congrArg (substitute p) ha
  have hpow : a^p=(Fintype.card G:Chain G)^(p-1)*a := by
    have h := scaled_idempotent_pow a (Fintype.card G) ha (p-1)
    rw [Nat.sub_add_cancel (Fact.out : p.Prime).one_lt.le] at h
    exact h
  have hnz : (Fintype.card G : ZMod p) ≠ 0 := by
    intro h
    exact ((Fact.out : p.Prime).coprime_iff_not_dvd.mp hcp)
      ((ZMod.natCast_eq_zero_iff _ _).mp h)
  have hfermat : (Fintype.card G : MonoidAlgebra (ZMod p) G)^(p-1)=1 := by
    have h := congrArg (MonoidAlgebra.singleOneRingHom (R:=ZMod p) (M:=G))
      (ZMod.pow_card_sub_one_eq_one hnz)
    simpa only [map_pow, map_natCast, map_one] using h
  have hre : reduce p a = reduce p b := by
    rw [show reduce p b = (reduce p a)^p from reduce_substitute p a,
      ← map_pow, hpow, map_mul, map_pow, map_natCast, hfermat, one_mul]
  have he := scaled_idempotents_eq p hcp ha hb hre
  have hax : a*x=(Fintype.card G:Chain G)*x := calc
    a*x = average P x := (average_eq_mul P x).symm
    _ = _ := average_on_closed φ P hfix x hx
  have hs := congrArg (substitute p) hax
  simp only [map_mul,map_natCast] at hs
  change b*substitute p x = _ at hs
  rw [← he] at hs
  have hz : φ (a*substitute p x)=0 := by rw [map_mul,ha_closed,zero_mul]
  rw [hs,map_mul,map_natCast] at hz
  exact (mul_eq_zero.mp hz).resolve_left
    (Nat.cast_ne_zero.mpr (ne_of_gt Fintype.card_pos))

omit [Fintype G] in
theorem substitute_mul (u v : ℕ) (x : Chain G) :
    substitute (u*v) x = substitute u (substitute v x) := by
  have h : (powMonoidHom (u*v) : G →* G) = (powMonoidHom u).comp (powMonoidHom v) := by
    ext g
    change g^(u*v) = (g^v)^u
    rw [← pow_mul, Nat.mul_comm]
  simp only [substitute, h, mapDomainRingHom_comp, RingHom.comp_apply]

/-- Every closed chain remains closed under multiplication of its direction
labels by an integer coprime to the number of directions. -/
theorem substitution_closed (φ : Chain G →+* K) (m : ℕ)
    (hm : m.Coprime (Fintype.card G)) (x : Chain G) (hx : φ x = 0) :
    φ (substitute m x) = 0 := by
  revert hm x hx
  induction m using Nat.recOnMul with
  | zero =>
    intro hm x hx
    have hc : Fintype.card G = 1 := by simpa using hm
    have : Subsingleton G := ⟨Fintype.card_le_one_iff.mp hc.le⟩
    have he : (powMonoidHom 0 : G →* G) = MonoidHom.id G := by
      ext g
      exact Subsingleton.elim _ _
    simpa [substitute, he] using hx
  | one =>
    intro _ x hx
    have he : (powMonoidHom 1 : G →* G) = MonoidHom.id G := by ext; simp
    simpa [substitute, he] using hx
  | prime p hp =>
    intro hm x hx
    have : Fact p.Prime := ⟨hp⟩
    exact prime_substitution_closed φ p hm x hx
  | mul a b ha hb =>
    intro hm x hx
    rw [substitute_mul]
    exact ha hm.coprime_mul_right _ (hb hm.coprime_mul_left x hx)

end DirectionSubstitution

section Evaluation

variable {K : Type*} [Field K] [CharZero K]

/-- The endpoint of a signed chain, for a given representation of directions. -/
noncomputable def evaluate (r : G →* K) : Chain G →+* K :=
  (MonoidAlgebra.lift ℤ K G r).toRingHom

omit [Fintype G] [CharZero K] in
@[simp] theorem evaluate_single (r : G →* K) (g : G) (c : ℤ) :
    evaluate r (single g c) = (c : K)*r g := by
  simp [evaluate, MonoidAlgebra.lift_single, zsmul_eq_mul]

omit [Fintype G] in
@[simp] theorem substitute_single (m : ℕ) (g : G) (c : ℤ) :
    substitute m (single g c) = single (g^m) c := by
  simp [substitute]

/-- Explicit signed-sum form of direction substitution. -/
theorem signed_sum_substitution (r : G →* K) (m : ℕ)
    (hm : m.Coprime (Fintype.card G)) (c : G → ℤ)
    (h : ∑ g, (c g : K)*r g = 0) :
    ∑ g, (c g : K)*(r g)^m = 0 := by
  let x : Chain G := ∑ g : G, single g (c g)
  have hx : evaluate r x = 0 := by simpa [x, map_sum] using h
  simpa [x, map_sum] using substitution_closed (evaluate r) m hm x hx

/-- A cyclic direction group represented by powers of a rotation. -/
def cyclicRotation {n : ℕ} [NeZero n] (z : K) (hz : z^n=1) :
    Multiplicative (ZMod n) →* K where
  toFun g := z^(Multiplicative.toAdd g).val
  map_one' := by change z^(0 : ZMod n).val = 1; simp
  map_mul' := by
    intro a b
    change z^((a.toAdd+b.toAdd).val) = z^a.toAdd.val*z^b.toAdd.val
    rw [ZMod.val_add, ← pow_eq_pow_mod _ hz, pow_add]

omit [CharZero K] in
@[simp] theorem cyclicRotation_natCast {n : ℕ} [NeZero n] {z : K}
    (hz : z^n=1) (k : ℕ) :
    cyclicRotation z hz (Multiplicative.ofAdd (k : ZMod n)) = z^k := by
  change z^(k : ZMod n).val = z^k
  rw [ZMod.val_natCast, ← pow_eq_pow_mod _ hz]

/-- Substitution applied directly to integer counts indexed by angles modulo n. -/
theorem cyclic_signed_sum_substitution {n : ℕ} [NeZero n] {z : K}
    (hz : z^n=1) {m : ℕ} (hm : m.Coprime n) (c : ZMod n → ℤ)
    (h : ∑ j : ZMod n, (c j : K)*z^j.val = 0) :
    ∑ j : ZMod n, (c j : K)*z^(j.val*m) = 0 := by
  have hcard : Fintype.card (Multiplicative (ZMod n)) = n := by simp
  have hm' : m.Coprime (Fintype.card (Multiplicative (ZMod n))) := by rwa [hcard]
  have h' : ∑ g : Multiplicative (ZMod n), (c g.toAdd : K)*cyclicRotation z hz g = 0 := by
    rw [← h]
    exact (Multiplicative.toAdd : Multiplicative (ZMod n) ≃ ZMod n).sum_comp
      (fun j => (c j : K)*z^j.val)
  have he := signed_sum_substitution (cyclicRotation z hz) m hm'
    (fun g => c g.toAdd) h'
  rw [← he]
  exact ((Multiplicative.toAdd : Multiplicative (ZMod n) ≃ ZMod n).sum_comp
    (fun j => (c j : K)*z^(j.val*m))).symm.trans
      (Finset.sum_congr rfl fun g _ => by simp [cyclicRotation, pow_mul])

end Evaluation

#print axioms exists_retraction
#print axioms scaled_idempotents_eq
#print axioms substitution_closed
#print axioms cyclic_signed_sum_substitution

end RotationChains
