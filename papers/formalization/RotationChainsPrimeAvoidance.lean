import RotationChains

/-!
# Closed chains by avoiding finitely many primes

A second proof of direction substitution, by avoidance of finitely many primes (Paper XV).
The only use of convolution is the prime congruence; the possible endpoints
of a fixed chain form a finite set. A nonzero endpoint cannot be divisible
by all large primes in the integer span of the directions.
-/

namespace RotationChains

open scoped BigOperators

variable {G : Type*} [CommGroup G] [Fintype G]
variable {A : Type*} [AddCommGroup A] [Module.IsTorsionFree ℤ A]

omit [Module.IsTorsionFree ℤ A] in
/-- A prime substitution applied to a closed chain has endpoint divisible
by that prime. A displacement map only needs additivity and preservation
of closure under shifts. -/
theorem endpoint_prime_multiple (f : Chain G →ₗ[ℤ] A)
    (hshift : ∀ g (z : Chain G), f z = 0 → f (step g * z) = 0)
    (p : ℕ) [Fact p.Prime] (x : Chain G) (hx : f x = 0) :
    ∃ y : Chain G, f (substitute p x) = p • f y := by
  have hmul (a : Chain G) : f (a*x) = 0 := by
    induction a using MonoidAlgebra.induction_on with
    | of g => exact hshift g x hx
    | add a b ha hb => rw [add_mul,map_add,ha,hb,add_zero]
    | smul r a ha => rw [smul_mul_assoc,map_smul,ha,smul_zero]
  have hpow : f (x^p) = 0 := by
    obtain ⟨k,hk⟩ := Nat.exists_eq_succ_of_ne_zero (Fact.out : p.Prime).ne_zero
    rw [hk,pow_succ]
    exact hmul _
  have hzero : reduce p (substitute p x - x^p) = 0 := by
    rw [map_sub, reduce_substitute, map_pow, sub_self]
  obtain ⟨y, hy⟩ := dvd_of_reduce_zero _ hzero
  refine ⟨y, ?_⟩
  have h := congrArg f hy
  rw [map_sub,hpow,sub_zero,← nsmul_eq_mul,map_nsmul] at h
  exact h

/-- In the integer span of finitely many directions, divisors of a fixed
nonzero displacement divide a single positive integer. Proved by inserting
one direction at a time: either a nonzero multiple can be replaced by the
previous directions, or the coefficient of the new direction is unique. -/
theorem finite_span_divisor_bound (s : Finset A) :
    ∀ v ∈ Submodule.span ℤ (s : Set A), v ≠ 0 →
      ∃ d : ℕ, 0 < d ∧ ∀ (p : ℕ) (w : A),
        w ∈ Submodule.span ℤ (s : Set A) → v = p • w → p ∣ d := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert u s _ ih =>
    simp only [Finset.coe_insert]
    intro v hv hv0
    let S := Submodule.span ℤ (s : Set A)
    by_cases hr : ∃ q : ℤ, q ≠ 0 ∧ q • u ∈ S
    · obtain ⟨q,hq0,hq⟩ := hr
      have hscale (t : A) (ht : t ∈ Submodule.span ℤ (insert u (s : Set A))) :
          q • t ∈ S := by
        obtain ⟨a,z,hz,he⟩ := Submodule.mem_span_insert.mp ht
        rw [he, smul_add, smul_comm q a]
        exact S.add_mem (S.smul_mem a hq) (S.smul_mem q hz)
      have hqv : q • v ≠ 0 := (smul_ne_zero_iff_right hq0).mpr hv0
      obtain ⟨d,hd,hdiv⟩ := ih (q • v) (hscale v hv) hqv
      refine ⟨d,hd,fun p w hw he => hdiv p (q • w) (hscale w hw) ?_⟩
      rw [he, smul_comm q p]
    · obtain ⟨a,z,hz,hveq⟩ := Submodule.mem_span_insert.mp hv
      have unique (a b : ℤ) (z t : A) (hz : z ∈ S) (ht : t ∈ S)
          (he : a • u + z = b • u + t) : a = b := by
        by_contra hne
        apply hr
        refine ⟨a-b,sub_ne_zero.mpr hne,?_⟩
        have hh : (a-b) • u = t-z := by
          calc
            (a-b) • u = (a • u + z) - (b • u + t) + (t-z) := by
              rw [sub_smul]
              abel
            _ = t-z := by rw [he,sub_self,zero_add]
        rw [hh]
        exact S.sub_mem ht hz
      have hcoeff (p : ℕ) (w : A) (hw : w ∈ Submodule.span ℤ (insert u (s : Set A)))
          (heq : v = p • w) :
          ∃ b : ℤ, ∃ t ∈ S, w = b • u + t ∧ a = (p : ℤ)*b := by
        obtain ⟨b,t,ht,hwt⟩ := Submodule.mem_span_insert.mp hw
        have he' : v = ((p : ℤ)*b) • u + (p : ℤ) • t := by
          rw [heq,hwt,← natCast_zsmul,smul_add,smul_smul]
        exact ⟨b,t,ht,hwt,unique a _ z _ hz (S.smul_mem _ ht) (hveq.symm.trans he')⟩
      by_cases ha : a = 0
      · have hvS : v ∈ S := by rw [hveq,ha,zero_smul,zero_add]; exact hz
        obtain ⟨d,hd,hdiv⟩ := ih v hvS hv0
        refine ⟨d,hd,?_⟩
        intro p w hw heq
        obtain ⟨b,t,ht,hwt,hab⟩ := hcoeff p w hw heq
        have hp : p ≠ 0 := by rintro rfl; exact hv0 (by simpa using heq)
        have hp' : (p : ℤ) ≠ 0 := by exact_mod_cast hp
        have hb : b = 0 := (mul_eq_zero.mp (hab.symm.trans ha)).resolve_left hp'
        have hwS : w ∈ S := by rw [hwt,hb,zero_smul,zero_add]; exact ht
        exact hdiv p w hwS heq
      · refine ⟨a.natAbs, Int.natAbs_pos.mpr ha, ?_⟩
        intro p w hw heq
        obtain ⟨b,_,_,_,hab⟩ := hcoeff p w hw heq
        exact ⟨b.natAbs, by rw [hab,Int.natAbs_mul,Int.natAbs_natCast]⟩

/-- The finitely many endpoints of single steps generate every attainable
endpoint by integer addition. -/
theorem endpoint_divisor_bound (f : Chain G →ₗ[ℤ] A) (x : Chain G) :
    ∃ d : ℕ, 0 < d ∧ ∀ (p : ℕ) (y : Chain G),
      f x ≠ 0 → f x = p • f y → p ∣ d := by
  classical
  by_cases hx : f x = 0
  · exact ⟨1, by decide, fun _ _ h _ => (h hx).elim⟩
  let s : Finset A := Finset.univ.image (fun g : G => f (step g))
  let S := Submodule.span ℤ (s : Set A)
  have hmem (z : Chain G) : f z ∈ S := by
    induction z using MonoidAlgebra.induction_on with
    | of g =>
      apply Submodule.subset_span
      exact Finset.mem_image.mpr ⟨g,Finset.mem_univ g,rfl⟩
    | add a b ha hb =>
      rw [map_add]
      exact S.add_mem ha hb
    | smul r a ha =>
      rw [map_smul]
      exact S.smul_mem r ha
  obtain ⟨d,hd,hdiv⟩ := finite_span_divisor_bound s (f x) (hmem x) hx
  exact ⟨d,hd,fun p y _ h => hdiv p (f y) (hmem y) h⟩

/-- Replace an integer by a positive congruent integer avoiding the prime
factors of a fixed nonzero integer. This uses only a product of primes. -/
theorem congruent_coprime_avoiding (m n d : ℕ) (hn : 0 < n) (hd : 0 < d)
    (hm : m.Coprime n) :
    ∃ M : ℕ, 0 < M ∧ M % n = m % n ∧ M.Coprime d := by
  classical
  let bad := d.primeFactors.filter (fun q => ¬ q ∣ m)
  let b := ∏ q ∈ bad, q
  have hb : 0 < b := by
    apply Finset.prod_pos
    intro q hq
    exact (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hq).1).pos
  refine ⟨m + b*n, by positivity, by simp, ?_⟩
  apply Nat.coprime_of_dvd
  intro q hq hM hqd
  by_cases hqm : q ∣ m
  · have hbn := Nat.dvd_sub hM hqm
    rw [Nat.add_sub_cancel_left] at hbn
    rcases hq.dvd_mul.mp hbn with h | h
    · obtain ⟨r, hr, hqr⟩ := (hq.prime.dvd_finsetProd_iff id).mp h
      have hr' := Finset.mem_filter.mp hr
      have he := (Nat.prime_dvd_prime_iff_eq hq
        (Nat.prime_of_mem_primeFactors hr'.1)).mp hqr
      exact hr'.2 (he ▸ hqm)
    · exact (Nat.Prime.not_coprime_iff_dvd.mpr ⟨q,hq,hqm,h⟩) hm
  · have hmem : q ∈ bad := Finset.mem_filter.mpr
      ⟨hq.mem_primeFactors hqd hd.ne', hqm⟩
    have h := Nat.dvd_sub hM ((Finset.dvd_prod_of_mem id hmem).mul_right n)
    change q ∣ m + b*n - b*n at h
    rw [Nat.add_sub_cancel] at h
    exact hqm h

theorem substitute_mod_card (k : ℕ) (x : Chain G) :
    substitute (k % Fintype.card G) x = substitute k x := by
  have he : (powMonoidHom (k % Fintype.card G) : G →* G) = powMonoidHom k := by
    ext g
    exact pow_mod_card g k
  simp only [substitute, he]

/-- The full direction-substitution theorem from the finite-orbit argument.
Neither the averaging map nor the scaled idempotent theorem is used. -/
theorem substitution_closed_of_shift (f : Chain G →ₗ[ℤ] A)
    (hshift : ∀ g (z : Chain G), f z = 0 → f (step g * z) = 0) (m : ℕ)
    (hm : m.Coprime (Fintype.card G)) (x : Chain G) (hx : f x = 0) :
    f (substitute m x) = 0 := by
  classical
  let n := Fintype.card G
  have hn : 0 < n := Fintype.card_pos
  choose d hdpos hd using
    (fun i : Fin n => endpoint_divisor_bound f (substitute i.val x))
  let D := ∏ i : Fin n, d i
  have hD : 0 < D := Finset.prod_pos fun i _ => hdpos i
  obtain ⟨M,hMpos,hMmod,hM⟩ := congruent_coprime_avoiding m n D hn hD hm
  have hstep (p : ℕ) [Fact p.Prime] (hp : p.Coprime D) (k : ℕ)
      (hk : f (substitute k x) = 0) : f (substitute (p*k) x) = 0 := by
    rw [substitute_mul]
    obtain ⟨y,hy⟩ := endpoint_prime_multiple f hshift p (substitute k x) hk
    let i : Fin n := ⟨(p*k)%n, Nat.mod_lt _ hn⟩
    have hi : substitute i.val x = substitute p (substitute k x) := by
      change substitute ((p*k)%Fintype.card G) x = _
      rw [substitute_mod_card, substitute_mul]
    by_contra hne
    have hdvd : p ∣ d i := hd i p y (by rwa [hi]) (by rwa [hi])
    exact ((Fact.out : p.Prime).coprime_iff_not_dvd.mp hp)
      (dvd_trans hdvd (Finset.dvd_prod_of_mem d (Finset.mem_univ i)))
  have hiter : ∀ a : ℕ, 0 < a → a.Coprime D →
      ∀ k : ℕ, f (substitute k x) = 0 → f (substitute (a*k) x) = 0 := by
    intro a
    induction a using Nat.recOnMul with
    | zero => omega
    | one => intro _ _ k hk; simpa only [one_mul] using hk
    | prime p hp =>
      intro _ hpc k hk
      have : Fact p.Prime := ⟨hp⟩
      exact hstep p hpc k hk
    | mul a b ha hb =>
      intro hpos hcop k hk
      have hapos : 0 < a := Nat.pos_of_ne_zero (fun he => by simp [he] at hpos)
      have hbpos : 0 < b := Nat.pos_of_ne_zero (fun he => by simp [he] at hpos)
      rw [mul_assoc]
      exact ha hapos hcop.coprime_mul_right _
        (hb hbpos hcop.coprime_mul_left k hk)
  have h1 : f (substitute 1 x) = 0 := by
    have he : (powMonoidHom 1 : G →* G) = MonoidHom.id G := by ext; simp
    simpa [substitute, he] using hx
  have hEq : substitute M x = substitute m x := by
    rw [← substitute_mod_card M, ← substitute_mod_card m]
    exact congrArg (fun k => substitute k x) hMmod
  rw [← hEq]
  simpa only [mul_one] using hiter M hMpos hM 1 h1

/-- Coordinate-free displacement form. The directions take values in an
additive torsion-free group. Each shift is realized by an additive map. -/
theorem additive_signed_sum_substitution (u : G → A)
    (hrot : ∀ g : G, ∃ T : A →+ A, ∀ h : G, T (u h) = u (g*h))
    (m : ℕ) (hm : m.Coprime (Fintype.card G)) (c : G → ℤ)
    (h : ∑ g, c g • u g = 0) :
    ∑ g, c g • u (g^m) = 0 := by
  let f : Chain G →ₗ[ℤ] A :=
    (Finsupp.linearCombination ℤ u).comp (MonoidAlgebra.coeffLinearEquiv ℤ).toLinearMap
  have hsingle (g : G) (k : ℤ) : f (MonoidAlgebra.single g k) = k • u g := by
    change Finsupp.linearCombination ℤ u (Finsupp.single g k) = _
    simp
  have hstep (g : G) : f (step g) = u g := by
    simpa [step] using hsingle g 1
  have hshift (g : G) (x : Chain G) (hx : f x = 0) : f (step g * x) = 0 := by
    obtain ⟨T,hT⟩ := hrot g
    have he (y : Chain G) : f (step g * y) = T (f y) := by
      induction y using MonoidAlgebra.induction_on with
      | of j =>
        change f (step g * step j) = T (f (step j))
        rw [← step_mul, hstep, hstep, hT]
      | add a b ha hb => simp only [mul_add,map_add,ha,hb]
      | smul r a ha => simp only [mul_smul_comm,map_smul,map_zsmul,ha]
    rw [he,hx,map_zero]
  let x : Chain G := ∑ g : G, MonoidAlgebra.single g (c g)
  have hx : f x = 0 := by simpa [x,map_sum,hsingle] using h
  simpa [x,map_sum,hsingle] using substitution_closed_of_shift f hshift m hm x hx

/-- The direction labels are angles modulo n; no multiplication on the
displacement space is required. -/
theorem cyclic_additive_signed_sum_substitution {n : ℕ} [NeZero n]
    (u : ZMod n → A)
    (hrot : ∀ j : ZMod n, ∃ T : A →+ A, ∀ k : ZMod n, T (u k) = u (j+k))
    (m : ℕ) (hm : m.Coprime n) (c : ZMod n → ℤ)
    (h : ∑ j : ZMod n, c j • u j = 0) :
    ∑ j : ZMod n, c j • u (m • j) = 0 := by
  let G := Multiplicative (ZMod n)
  let r : G → A := fun g => u g.toAdd
  let e : G ≃ ZMod n := Multiplicative.toAdd
  have hrot' (g : G) : ∃ T : A →+ A, ∀ k : G, T (r k) = r (g*k) := by
    obtain ⟨T,hT⟩ := hrot g.toAdd
    exact ⟨T,fun k => hT k.toAdd⟩
  have hm' : m.Coprime (Fintype.card G) := by simpa [G] using hm
  have h' : ∑ g : G, c g.toAdd • r g = 0 := by
    rw [← h]
    exact e.sum_comp (fun j => c j • u j)
  have hh := additive_signed_sum_substitution r hrot' m hm' (fun g => c g.toAdd) h'
  rw [← hh]
  exact ((e.sum_comp (fun j => c j • u (m • j))).symm).trans
    (Finset.sum_congr rfl fun g _ => rfl)

variable {K : Type*} [Field K] [CharZero K]

/-- Specialization to a field-valued direction representation, with the
same statement as the original averaging theorem. -/
theorem substitution_closed_prime_avoidance (φ : Chain G →+* K) (m : ℕ)
    (hm : m.Coprime (Fintype.card G)) (x : Chain G) (hx : φ x = 0) :
    φ (substitute m x) = 0 := by
  let f := φ.toAddMonoidHom.toIntLinearMap
  have hshift (g : G) (z : Chain G) (hz : f z = 0) : f (step g * z) = 0 := by
    change φ z = 0 at hz
    change φ (step g * z) = 0
    rw [map_mul,hz,mul_zero]
  exact substitution_closed_of_shift f hshift m hm x hx

/-- Explicit signed sums over the finite direction group, derived by the
prime-avoidance argument. -/
theorem signed_sum_substitution_prime_avoidance (r : G →* K) (m : ℕ)
    (hm : m.Coprime (Fintype.card G)) (c : G → ℤ)
    (h : ∑ g, (c g : K)*r g = 0) :
    ∑ g, (c g : K)*(r g)^m = 0 := by
  let x : Chain G := ∑ g : G, MonoidAlgebra.single g (c g)
  have hx : evaluate r x = 0 := by simpa [x, map_sum] using h
  simpa [x, map_sum] using substitution_closed_prime_avoidance (evaluate r) m hm x hx

#print axioms finite_span_divisor_bound
#print axioms endpoint_divisor_bound
#print axioms congruent_coprime_avoiding
#print axioms substitution_closed_of_shift
#print axioms additive_signed_sum_substitution
#print axioms cyclic_additive_signed_sum_substitution
#print axioms substitution_closed_prime_avoidance
#print axioms signed_sum_substitution_prime_avoidance

end RotationChains
