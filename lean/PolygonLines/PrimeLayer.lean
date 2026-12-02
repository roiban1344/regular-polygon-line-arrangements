import PolygonLines.Galois

/-!
# The only relation among the `p`-th roots of unity over `ℚ(ζ_N)`

Let `p` be a prime not dividing `N`, and let `ω` be a primitive `Np`-th root of unity, so that
`ω ^ p` is a primitive `N`-th root and `ζ = ω ^ N` is a primitive `p`-th root. If
`∑_{i<p} a_i ζ^i = 0` with every `a_i` in `ℚ(ω ^ p)`, then all `a_i` are equal.

This is the step of Poonen and Rubinstein's Lemma 3 that splits a vanishing sum of roots of unity
according to a prime. The proof does not use degrees of field extensions. For `k = 1, …, p - 1`, the
Chinese remainder theorem gives `u ≡ 1 (mod N)` and `u ≡ k (mod p)`; replacing `ω` by `ω ^ u`
(`aeval_eq_zero_iff`) fixes `ω ^ p` and sends `ζ` to `ζ ^ k`, so `∑ a_i ζ^{ki} = 0`. Summing these
relations against `ζ^{k(p-j)}` (`mul_eq_sum_sum`) isolates `p a_j = ∑ a_i`.
-/

namespace PolygonLines

open Polynomial Finset

/-- `∑_{k<p} ζ^{km}` is `p` if `p ∣ m` and `0` otherwise, for a primitive `p`-th root `ζ`, `p` prime. -/
lemma sum_pow_mul_eq {p : ℕ} (hp : p.Prime) {ζ : ℂ} (hζ : IsPrimitiveRoot ζ p) (m : ℕ) :
    ∑ k ∈ range p, ζ ^ (k * m) = if p ∣ m then (p : ℂ) else 0 := by
  split_ifs with h
  · obtain ⟨c, rfl⟩ := h
    rw [sum_congr rfl (fun x _ => by
      rw [show x * (p * c) = p * (x * c) by ring, pow_mul, hζ.pow_eq_one, one_pow])]
    simp
  · have hm : IsPrimitiveRoot (ζ ^ m) p :=
      hζ.pow_of_coprime m (Nat.Coprime.symm ((Nat.Prime.coprime_iff_not_dvd hp).mpr h))
    have := hm.geom_sum_eq_zero hp.one_lt
    simpa [← pow_mul, mul_comm] using this

lemma pow_eq_pow_of_modEq {ω : ℂ} {m a b : ℕ} (hord : orderOf ω = m) (h : a ≡ b [MOD m]) :
    ω ^ a = ω ^ b := by
  rw [← pow_mod_orderOf ω a, ← pow_mod_orderOf ω b, hord]
  exact congrArg (ω ^ ·) h

lemma dvd_sub_add_iff {p i j : ℕ} (hi : i < p) (hj : j < p) : p ∣ p - j + i ↔ i = j := by
  constructor
  · rintro ⟨c, hc⟩
    rcases c with _ | _ | c
    · omega
    · have : p * (0 + 1) = p := by ring
      omega
    · have : p * (c + 1 + 1) = p * c + 2 * p := by ring
      omega
  · rintro rfl
    simp [Nat.sub_add_cancel hj.le]

/-- **Inversion.** For a primitive `p`-th root `ζ`, `p` prime, the values `B j` are recovered from the
sums `∑_i B i ζ^{ki}`: `p B_j = ∑_k ζ^{k(p-j)} ∑_i B_i ζ^{ki}`. -/
lemma mul_eq_sum_sum {p : ℕ} (hp : p.Prime) {ζ : ℂ} (hζ : IsPrimitiveRoot ζ p) (B : ℕ → ℂ) {j : ℕ}
    (hj : j < p) :
    (p : ℂ) * B j = ∑ k ∈ range p, ζ ^ (k * (p - j)) * ∑ i ∈ range p, B i * ζ ^ (k * i) := by
  calc (p : ℂ) * B j = ∑ i ∈ range p, B i * (if p ∣ p - j + i then (p : ℂ) else 0) := by
        rw [Finset.sum_eq_single j]
        · simp [Nat.sub_add_cancel hj.le, mul_comm]
        · intro i hi hij
          simp [show ¬p ∣ p - j + i from
            fun hd => hij ((dvd_sub_add_iff (mem_range.mp hi) hj).mp hd)]
        · intro h'
          exact absurd (mem_range.mpr hj) h'
    _ = ∑ i ∈ range p, B i * ∑ k ∈ range p, ζ ^ (k * (p - j + i)) := by
        simp_rw [sum_pow_mul_eq hp hζ]
    _ = _ := by
        simp_rw [Finset.mul_sum]
        rw [Finset.sum_comm]
        refine sum_congr rfl (fun k _ => sum_congr rfl (fun i _ => ?_))
        rw [Nat.mul_add, pow_add]
        ring

/-- **Splitting by a prime.** If `p ∤ N` and `∑_{i<p} a_i ω^{Ni} = 0` with `a_i = A_i(ω^p)` for
polynomials `A_i` with rational coefficients, then all `a_i` are equal. -/
theorem coeff_eq_of_sum_eq_zero {N p : ℕ} (hp : p.Prime) (hpN : ¬p ∣ N) (hN : 0 < N) {ω : ℂ}
    (hω : IsPrimitiveRoot ω (N * p)) (A : ℕ → ℚ[X])
    (h : ∑ i ∈ range p, aeval (ω ^ p) (A i) * ω ^ (N * i) = 0) {i j : ℕ} (hi : i < p) (hj : j < p) :
    aeval (ω ^ p) (A i) = aeval (ω ^ p) (A j) := by
  set a : ℕ → ℂ := fun i => aeval (ω ^ p) (A i) with ha
  have hNp : 0 < N * p := Nat.mul_pos hN hp.pos
  have hζ : IsPrimitiveRoot (ω ^ N) p := hω.pow hNp rfl
  have hcop : N.Coprime p := Nat.Coprime.symm ((Nat.Prime.coprime_iff_not_dvd hp).mpr hpN)
  have hord : orderOf ω = N * p := hω.eq_orderOf.symm
  -- The relation for every `k`.
  have hk : ∀ k ∈ range p, ∑ i ∈ range p, a i * (ω ^ N) ^ (k * i) =
      if k = 0 then ∑ i ∈ range p, a i else 0 := by
    intro k hk
    split_ifs with hk0
    · simp [hk0]
    have hk1 : 0 < k := Nat.pos_of_ne_zero hk0
    have hkp : k < p := mem_range.mp hk
    obtain ⟨u, hu1, huk⟩ := Nat.chineseRemainder hcop 1 k
    have huN : u.Coprime N := by
      have := Nat.ModEq.gcd_eq hu1
      rw [Nat.gcd_one_left] at this
      exact this
    have hup : u.Coprime p := by
      have := Nat.ModEq.gcd_eq huk
      show Nat.gcd u p = 1
      rw [this]
      exact Nat.Coprime.symm ((Nat.Prime.coprime_iff_not_dvd hp).mpr
        (fun hd => absurd (Nat.le_of_dvd hk1 hd) (not_le.mpr hkp)))
    have hξ : IsPrimitiveRoot (ω ^ u) (N * p) := hω.pow_of_coprime u (Nat.Coprime.mul_right huN hup)
    let Q : ℚ[X] := ∑ i ∈ range p, (A i).comp (X ^ p) * X ^ (N * i)
    have hQ : aeval ω Q = 0 := by
      simpa [Q, aeval_comp] using h
    have hQ' := (aeval_eq_zero_iff hNp hω hξ Q).mp hQ
    have e1 : (ω ^ u) ^ p = ω ^ p := by
      rw [← pow_mul]
      apply pow_eq_pow_of_modEq hord
      rw [mul_comm u p]
      have := Nat.ModEq.mul_left' p hu1
      rwa [mul_one, mul_comm p N] at this
    have e2 : ∀ i, (ω ^ u) ^ (N * i) = (ω ^ N) ^ (k * i) := by
      intro i
      rw [← pow_mul, ← pow_mul]
      apply pow_eq_pow_of_modEq hord
      rw [show N * (k * i) = k * (N * i) by ring]
      apply Nat.ModEq.of_mul_right i
      rw [show N * p * i = p * (N * i) by ring]
      exact Nat.ModEq.mul_right' (N * i) huk
    simpa [Q, aeval_comp, e1, e2, ha] using hQ'
  have key : ∀ j < p, (p : ℂ) * a j = ∑ i ∈ range p, a i := by
    intro j hj
    rw [mul_eq_sum_sum hp hζ a hj, sum_congr rfl (fun k hk' => by rw [hk k hk'])]
    simp [mul_ite, Finset.mem_range.mpr hp.pos]
  have := (key i hi).trans (key j hj).symm
  exact mul_left_cancel₀ (by exact_mod_cast hp.ne_zero) this

end PolygonLines
