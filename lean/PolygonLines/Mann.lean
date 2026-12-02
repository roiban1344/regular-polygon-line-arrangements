import PolygonLines.PrimeLayer

/-!
# Mann's theorem

A relation `∑_{i ∈ S} c_i z_i = 0` among roots of unity `z_i`, with rational coefficients `c_i`, is
*minimal* if no proper nonempty subsum vanishes. Mann's theorem (Poonen and Rubinstein, Lemma 1) says
that after a rotation all `z_i` of a minimal relation are `m`-th roots of unity, where `m` is
squarefree and every prime factor of `m` is at most the number of terms. We state the rotation as
`z_i ^ m = z_j ^ m`.

Suppose all `z_i` are `M`-th roots of unity, and let `p` be a prime factor of `M`. We show that all
`z_i ^ (M / p)` are equal in two cases; then the `z_i / z_j` are `(M / p)`-th roots of unity, and
induction on `M` gives the theorem.

* `p ^ 2 ∣ M` (`pow_div_eq_of_sq_dvd`). For `t < p` the exponent `u = 1 + (M / p) t` is prime to `M`,
  and `ω ↦ ω ^ u` multiplies `ω ^ i` by `ζ ^ (t i)`, `ζ = ω ^ (M / p)`. The sums of the terms in each
  class of exponents modulo `p` are therefore all zero (`mul_eq_sum_sum`), and by minimality there is
  only one class.
* `p ∣ M`, `p ^ 2 ∤ M` and `p` is larger than the number of terms (`pow_div_eq_of_card_lt`). Write
  `M = p N` and split the terms by their component in the `p`-th roots of unity. By
  `coeff_eq_of_sum_eq_zero` the `p` partial sums are equal; one of them is empty, so all are zero, and
  by minimality there is only one class.

As in `PrimeLayer`, the only input from field theory is that a polynomial with rational coefficients
vanishing at one primitive root vanishes at all of them (`aeval_eq_zero_iff`).
-/

namespace PolygonLines

open Polynomial Finset

variable {ι : Type*}

/-- `∑_{i ∈ S} c_i z_i = 0`, and no proper nonempty subsum vanishes. -/
def IsMinimalRelation (S : Finset ι) (c : ι → ℚ) (z : ι → ℂ) : Prop :=
  ∑ i ∈ S, (c i : ℂ) * z i = 0 ∧
    ∀ T ⊆ S, T.Nonempty → ∑ i ∈ T, (c i : ℂ) * z i = 0 → T = S

/-- If the terms of a minimal relation fall into classes whose sums all vanish, there is only one
class. -/
lemma eq_of_minimal {S : Finset ι} {c : ι → ℚ} {z : ι → ℂ} (hmin : IsMinimalRelation S c z)
    {r : ι → ℕ} (h : ∀ j ∈ S, ∑ i ∈ S with r i = r j, (c i : ℂ) * z i = 0) :
    ∀ i ∈ S, ∀ j ∈ S, r i = r j := by
  intro i hi j hj
  have hT := hmin.2 (S.filter (fun i => r i = r j)) (filter_subset _ S) ⟨j, mem_filter.mpr ⟨hj, rfl⟩⟩ (h j hj)
  have : i ∈ S.filter (fun i => r i = r j) := by rw [hT]; exact hi
  exact (mem_filter.mp this).2

/-- Every `M`-th root of unity is a power of a primitive `M`-th root `ω`. -/
lemma exists_exponents {S : Finset ι} {z : ι → ℂ} {M : ℕ} (hM : 0 < M) {ω : ℂ}
    (hω : IsPrimitiveRoot ω M) (hz : ∀ i ∈ S, z i ^ M = 1) : ∃ e : ι → ℕ, ∀ i ∈ S, ω ^ e i = z i := by
  have : NeZero M := ⟨hM.ne'⟩
  have : ∀ i, ∃ k, i ∈ S → ω ^ k = z i := by
    intro i
    by_cases hi : i ∈ S
    · obtain ⟨k, -, hk⟩ := hω.eq_pow_of_pow_eq_one (hz i hi)
      exact ⟨k, fun _ => hk⟩
    · exact ⟨0, fun h => absurd h hi⟩
  choose e he using this
  exact ⟨e, he⟩

lemma aeval_sum_eq {S : Finset ι} {c : ι → ℚ} (e : ι → ℕ) (ξ : ℂ) :
    aeval ξ (∑ i ∈ S, C (c i) * X ^ e i) = ∑ i ∈ S, (c i : ℂ) * ξ ^ e i := by
  simp [map_sum]

/-- **The case `p ^ 2 ∣ M`.** -/
theorem pow_div_eq_of_sq_dvd {S : Finset ι} {c : ι → ℚ} {z : ι → ℂ} {M p : ℕ} (hp : p.Prime)
    (hM : 0 < M) (hpp : p * p ∣ M) (hz : ∀ i ∈ S, z i ^ M = 1) (hmin : IsMinimalRelation S c z) :
    ∀ i ∈ S, ∀ j ∈ S, z i ^ (M / p) = z j ^ (M / p) := by
  obtain ⟨k, hk⟩ := hpp
  have hL : M / p = p * k := Nat.div_eq_of_eq_mul_left hp.pos (by rw [hk]; ring)
  have hML : M = M / p * p := by rw [hL, hk]; ring
  obtain ⟨ω, hω⟩ : ∃ ω : ℂ, IsPrimitiveRoot ω M := ⟨_, Complex.isPrimitiveRoot_exp M hM.ne'⟩
  obtain ⟨e, he⟩ := exists_exponents hM hω hz
  have hζ : IsPrimitiveRoot (ω ^ (M / p)) p := hω.pow hM hML
  have hordζ : orderOf (ω ^ (M / p)) = p := hζ.eq_orderOf.symm
  have hzi : ∀ i ∈ S, z i ^ (M / p) = (ω ^ (M / p)) ^ (e i % p) := by
    intro i hi
    rw [← he i hi, ← pow_mul, mul_comm (e i), pow_mul]
    exact pow_eq_pow_of_modEq hordζ (Nat.mod_modEq _ _).symm
  suffices hr : ∀ i ∈ S, ∀ j ∈ S, e i % p = e j % p by
    intro i hi j hj
    rw [hzi i hi, hzi j hj, hr i hi j hj]
  apply eq_of_minimal hmin
  let B : ℕ → ℂ := fun r => ∑ i ∈ S with e i % p = r, (c i : ℂ) * z i
  have hrel : ∀ t ∈ range p, ∑ r ∈ range p, B r * (ω ^ (M / p)) ^ (t * r) = 0 := by
    intro t _
    have hu : (1 + M / p * t).Coprime M := by
      refine Nat.coprime_of_dvd (fun q hq hqu hqM => ?_)
      have hqL : q ∣ M / p := by
        rw [hL]
        rw [hk] at hqM
        rcases (Nat.Prime.dvd_mul hq).mp hqM with h | h
        · rcases (Nat.Prime.dvd_mul hq).mp h with h | h <;> exact Dvd.dvd.mul_right h k
        · exact Dvd.dvd.mul_left h p
      have h1 : q ∣ 1 := (Nat.dvd_add_iff_left (hqL.mul_right t)).mpr hqu
      exact hq.ne_one (Nat.dvd_one.mp h1)
    have hξ : IsPrimitiveRoot (ω ^ (1 + M / p * t)) M := hω.pow_of_coprime _ hu
    have hQ : aeval ω (∑ i ∈ S, C (c i) * X ^ e i) = 0 := by
      rw [aeval_sum_eq, ← hmin.1]
      exact sum_congr rfl (fun i hi => by rw [he i hi])
    have hQ' := (aeval_eq_zero_iff hM hω hξ _).mp hQ
    rw [aeval_sum_eq] at hQ'
    have hpow : ∀ i ∈ S, (ω ^ (1 + M / p * t)) ^ e i = z i * (ω ^ (M / p)) ^ (t * (e i % p)) := by
      intro i hi
      rw [← pow_mul, add_mul, one_mul, pow_add, he i hi, mul_assoc, pow_mul ω (M / p) (t * e i)]
      congr 1
      exact pow_eq_pow_of_modEq hordζ (Nat.ModEq.mul_left t (Nat.mod_modEq _ _).symm)
    rw [sum_congr rfl (fun i hi => by rw [hpow i hi]),
      ← sum_fiberwise_of_maps_to (g := fun i => e i % p) (t := range p)
        (fun i _ => mem_range.mpr (Nat.mod_lt _ hp.pos))] at hQ'
    rw [← hQ']
    refine sum_congr rfl (fun r _ => ?_)
    rw [sum_mul]
    refine sum_congr rfl (fun i hi => ?_)
    rw [(mem_filter.mp hi).2, mul_assoc]
  intro j _
  have := mul_eq_sum_sum hp hζ B (Nat.mod_lt (e j) hp.pos)
  rw [sum_congr rfl (fun t ht => by rw [hrel t ht, mul_zero]), sum_const_zero] at this
  exact (mul_eq_zero.mp this).resolve_left (by exact_mod_cast hp.ne_zero)

/-- **The case `p ∥ M` with more than the number of terms.** -/
theorem pow_div_eq_of_card_lt {S : Finset ι} {c : ι → ℚ} {z : ι → ℂ} {M p : ℕ} (hp : p.Prime)
    (hM : 0 < M) (hpM : p ∣ M) (hpp : ¬p * p ∣ M) (hS : S.card < p) (hz : ∀ i ∈ S, z i ^ M = 1)
    (hmin : IsMinimalRelation S c z) : ∀ i ∈ S, ∀ j ∈ S, z i ^ (M / p) = z j ^ (M / p) := by
  obtain ⟨N, hN⟩ := hpM
  have hMN : M / p = N := by rw [hN]; exact Nat.mul_div_cancel_left N hp.pos
  rw [hMN]
  have hpN : ¬p ∣ N := fun h => hpp (hN ▸ Nat.mul_dvd_mul_left p h)
  have hN0 : 0 < N := Nat.pos_of_ne_zero (by rintro rfl; simp at hN; omega)
  have hcop : N.Coprime p := Nat.Coprime.symm ((Nat.Prime.coprime_iff_not_dvd hp).mpr hpN)
  obtain ⟨ω, hω⟩ : ∃ ω : ℂ, IsPrimitiveRoot ω M := ⟨_, Complex.isPrimitiveRoot_exp M hM.ne'⟩
  have hω' : IsPrimitiveRoot ω (N * p) := by rw [mul_comm, ← hN]; exact hω
  have hord : orderOf ω = M := hω.eq_orderOf.symm
  have hζ : IsPrimitiveRoot (ω ^ N) p := hω'.pow (Nat.mul_pos hN0 hp.pos) rfl
  have hordζ : orderOf (ω ^ N) = p := hζ.eq_orderOf.symm
  obtain ⟨e, he⟩ := exists_exponents hM hω hz
  -- `N x + p y ≡ 1 (mod M)`
  obtain ⟨u, hu0, hu1⟩ := Nat.chineseRemainder hcop 0 1
  obtain ⟨v, hv1, hv0⟩ := Nat.chineseRemainder hcop 1 0
  obtain ⟨x, rfl⟩ := (Nat.modEq_zero_iff_dvd).mp hu0
  obtain ⟨y, rfl⟩ := (Nat.modEq_zero_iff_dvd).mp hv0
  have hxy : N * x + p * y ≡ 1 [MOD M] := by
    rw [hN, mul_comm p N]
    refine (Nat.modEq_and_modEq_iff_modEq_mul hcop).mp ⟨?_, ?_⟩
    · simpa using Nat.ModEq.add hu0 hv1
    · simpa using Nat.ModEq.add hu1 hv0
  -- `z_i = (ω ^ N) ^ (g i) (ω ^ p) ^ (y e_i)` with `g i < p`
  let g : ι → ℕ := fun i => x * e i % p
  have hdec : ∀ i ∈ S, z i = ω ^ (N * g i) * (ω ^ p) ^ (y * e i) := by
    intro i hi
    show z i = ω ^ (N * (x * e i % p)) * (ω ^ p) ^ (y * e i)
    rw [pow_mul, pow_eq_pow_of_modEq hordζ (Nat.mod_modEq (x * e i) p), ← pow_mul, ← pow_mul,
      ← pow_add, ← he i hi]
    apply pow_eq_pow_of_modEq hord
    have := Nat.ModEq.mul_right (e i) hxy
    rw [one_mul] at this
    rw [show N * (x * e i) + p * (y * e i) = (N * x + p * y) * e i by ring]
    exact this.symm
  let A : ℕ → ℚ[X] := fun b => ∑ i ∈ S with g i = b, C (c i) * X ^ (y * e i)
  have hA : ∀ b, aeval (ω ^ p) (A b) * ω ^ (N * b) = ∑ i ∈ S with g i = b, (c i : ℂ) * z i := by
    intro b
    rw [aeval_sum_eq, sum_mul]
    refine sum_congr rfl (fun i hi => ?_)
    rw [hdec i (mem_filter.mp hi).1, (mem_filter.mp hi).2]
    ring
  have hsum : ∑ b ∈ range p, aeval (ω ^ p) (A b) * ω ^ (N * b) = 0 := by
    rw [sum_congr rfl (fun b _ => hA b), sum_fiberwise_of_maps_to (g := g)
      (fun i _ => mem_range.mpr (Nat.mod_lt _ hp.pos))]
    exact hmin.1
  -- One class is empty.
  obtain ⟨b0, hb0, hb0S⟩ := exists_mem_notMem_of_card_lt_card
    (s := S.image g) (t := range p) (by rw [card_range]; exact lt_of_le_of_lt card_image_le hS)
  have hA0 : aeval (ω ^ p) (A b0) = 0 := by
    have : S.filter (fun i => g i = b0) = ∅ :=
      filter_eq_empty_iff.mpr (fun i hi h => hb0S (mem_image.mpr ⟨i, hi, h⟩))
    simp [A, this]
  have hg : ∀ i ∈ S, ∀ j ∈ S, g i = g j := by
    apply eq_of_minimal hmin
    intro j _
    rw [← hA, coeff_eq_of_sum_eq_zero hp hpN hN0 hω' A hsum (Nat.mod_lt _ hp.pos) (mem_range.mp hb0),
      hA0, zero_mul]
  have hone : ∀ a, ((ω ^ p) ^ a) ^ N = 1 := fun a => by
    rw [← pow_mul, ← pow_mul, show p * (a * N) = M * a by rw [hN]; ring, pow_mul, hω.pow_eq_one,
      one_pow]
  intro i hi j hj
  rw [hdec i hi, hdec j hj, mul_pow, mul_pow, hone, hone, hg i hi j hj]

/-- **Mann's theorem.** In a minimal relation among `M`-th roots of unity, all `z_i ^ m` are equal for
a squarefree divisor `m` of `M` whose prime factors are at most the number of terms. -/
theorem mann (M : ℕ) (hM : 0 < M) {S : Finset ι} {c : ι → ℚ} {z : ι → ℂ}
    (hz : ∀ i ∈ S, z i ^ M = 1) (hmin : IsMinimalRelation S c z) :
    ∃ m, m ∣ M ∧ Squarefree m ∧ (∀ p, p.Prime → p ∣ m → p ≤ S.card) ∧
      ∀ i ∈ S, ∀ j ∈ S, z i ^ m = z j ^ m := by
  induction M using Nat.strong_induction_on generalizing z with
  | _ M ih =>
  by_cases h : ∃ p, p.Prime ∧ p ∣ M ∧ (p * p ∣ M ∨ S.card < p)
  · obtain ⟨p, hp, hpM, hcase⟩ := h
    have key : ∀ i ∈ S, ∀ j ∈ S, z i ^ (M / p) = z j ^ (M / p) := by
      by_cases hpp : p * p ∣ M
      · exact pow_div_eq_of_sq_dvd hp hM hpp hz hmin
      · exact pow_div_eq_of_card_lt hp hM hpM hpp (hcase.resolve_left hpp) hz hmin
    rcases S.eq_empty_or_nonempty with hS | ⟨j0, hj0⟩
    · refine ⟨1, one_dvd _, squarefree_one, fun p hp hp1 => ?_, by simp [hS]⟩
      exact absurd (Nat.le_of_dvd one_pos hp1) (not_le.mpr hp.one_lt)
    have hz0 : z j0 ≠ 0 := by
      intro h0
      have := hz j0 hj0
      rw [h0, zero_pow hM.ne'] at this
      exact zero_ne_one this
    have hlt : M / p < M := Nat.div_lt_self hM hp.one_lt
    have hpos : 0 < M / p := Nat.div_pos (Nat.le_of_dvd hM hpM) hp.pos
    have hz' : ∀ i ∈ S, (z i / z j0) ^ (M / p) = 1 := by
      intro i hi
      rw [div_pow, key i hi j0 hj0, div_self (pow_ne_zero _ hz0)]
    have hmin' : IsMinimalRelation S c (fun i => z i / z j0) := by
      have hdiv : ∀ T : Finset ι, ∑ i ∈ T, (c i : ℂ) * (z i / z j0) = (∑ i ∈ T, (c i : ℂ) * z i) / z j0 :=
        fun T => by simp only [div_eq_mul_inv, sum_mul, mul_assoc]
      refine ⟨by rw [hdiv, hmin.1, zero_div], fun T hT hne h0 => hmin.2 T hT hne ?_⟩
      rw [hdiv] at h0
      exact (div_eq_zero_iff.mp h0).resolve_right hz0
    obtain ⟨m, hm, hsq, hprimes, hzm⟩ := ih (M / p) hlt hpos hz' hmin'
    refine ⟨m, hm.trans (Nat.div_dvd_of_dvd hpM), hsq, hprimes, fun i hi j hj => ?_⟩
    have := hzm i hi j hj
    simp only [div_pow] at this
    exact (div_left_inj' (pow_ne_zero _ hz0)).mp this
  · push Not at h
    refine ⟨M, dvd_rfl, ?_, fun p hp hpM => ?_, fun i hi j hj => by rw [hz i hi, hz j hj]⟩
    · rw [Nat.squarefree_iff_prime_squarefree]
      intro q hq hqq
      have hq' : q.Prime := hq
      exact (h q hq' (dvd_trans (dvd_mul_right q q) hqq)).1 hqq
    · exact (h p hp hpM).2

end PolygonLines
