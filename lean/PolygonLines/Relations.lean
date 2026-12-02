import PolygonLines.Mann

/-!
# Minimal relations and the construction `(R_p : T_1, …, T_j)`

Following Poonen and Rubinstein, a *relation* is a finite multiset of roots of unity whose sum is
zero; its *weight* is the number of its elements, counted with multiplicity. It is *minimal* if it is
nonempty and no proper nonempty sub-multiset has sum zero.

Let `p` be a prime not dividing `N`, and let `ω` be a primitive `Np`-th root of unity, so that
`ζ = ω ^ N` is a primitive `p`-th root. Every `Np`-th root of unity is `c ζ ^ b` with `c ^ N = 1` and
`b < p` (`exists_class`), so a relation among `Np`-th roots splits as `S = ∑_{b<p} f_b ζ ^ b` with
multisets `f_b` of `N`-th roots (`exists_decomposition`). The sums of the `f_b` are all equal
(`sum_eq_of_decomposition`, from `coeff_eq_of_sum_eq_zero`).

`structure_of_minimal` is Lemma 3 of Poonen and Rubinstein: if `S` is minimal, its weight is less than
`2p`, and `S` does not lie in a single class `μ_N ζ ^ b` (up to rotation), then the common sum `v` of
the `f_b` is a single `N`-th root of unity, one of the `f_b` is `{v}`, and for every `b` the multiset
`T_b = {v} + (-f_b)` is a minimal relation. In the notation of Poonen and Rubinstein, `S` is
`(R_p : T_b, …)`, the `T_b` with `f_b ≠ {v}` being rotated to share the root `v` with `R_p`.
-/

namespace PolygonLines

open Polynomial Finset

/-- A minimal relation: a nonempty multiset with sum zero, no proper nonempty sub-multiset of which
has sum zero. -/
def IsMinimal (S : Multiset ℂ) : Prop :=
  S ≠ 0 ∧ S.sum = 0 ∧ ∀ T ≤ S, T.sum = 0 → T = 0 ∨ T = S

lemma multiset_eq_sum_filter {α : Type*} (S : Multiset α) (g : α → ℕ) (p : ℕ)
    (hg : ∀ z ∈ S, g z < p) : S = ∑ b ∈ range p, S.filter (fun z => g z = b) := by
  induction S using Multiset.induction_on with
  | empty => simp
  | cons a S ih =>
    have h1 := ih (fun z hz => hg z (Multiset.mem_cons_of_mem hz))
    have ha : g a ∈ range p := mem_range.mpr (hg a (Multiset.mem_cons_self a S))
    simp only [Multiset.filter_cons, sum_add_distrib, sum_ite_eq, ha, ite_true, ← h1,
      Multiset.singleton_add]

lemma sum_of_sum {ι : Type*} (s : Finset ι) (M : ι → Multiset ℂ) :
    (∑ b ∈ s, M b).sum = ∑ b ∈ s, (M b).sum := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [sum_insert ha, sum_insert ha, Multiset.sum_add, ih]

/-- Every `Np`-th root of unity is `c (ω ^ N) ^ b` with `c ^ N = 1` and `b < p`. -/
lemma exists_class {N p : ℕ} (hp : p.Prime) (hN : 0 < N) (hpN : ¬p ∣ N) {ω : ℂ}
    (hω : IsPrimitiveRoot ω (N * p)) {z : ℂ} (hz : z ^ (N * p) = 1) :
    ∃ b < p, ∃ c : ℂ, c ^ N = 1 ∧ z = c * (ω ^ N) ^ b := by
  have hNp : 0 < N * p := Nat.mul_pos hN hp.pos
  have hcop : N.Coprime p := Nat.Coprime.symm ((Nat.Prime.coprime_iff_not_dvd hp).mpr hpN)
  have hord : orderOf ω = N * p := hω.eq_orderOf.symm
  have hordζ : orderOf (ω ^ N) = p := (hω.pow hNp rfl).eq_orderOf.symm
  have : NeZero (N * p) := ⟨hNp.ne'⟩
  obtain ⟨e, -, rfl⟩ := hω.eq_pow_of_pow_eq_one hz
  obtain ⟨u, hu0, hu1⟩ := Nat.chineseRemainder hcop 0 1
  obtain ⟨v, hv1, hv0⟩ := Nat.chineseRemainder hcop 1 0
  obtain ⟨x, rfl⟩ := (Nat.modEq_zero_iff_dvd).mp hu0
  obtain ⟨y, rfl⟩ := (Nat.modEq_zero_iff_dvd).mp hv0
  have hxy : N * x + p * y ≡ 1 [MOD N * p] := by
    refine (Nat.modEq_and_modEq_iff_modEq_mul hcop).mp ⟨?_, ?_⟩
    · simpa using Nat.ModEq.add hu0 hv1
    · simpa using Nat.ModEq.add hu1 hv0
  refine ⟨x * e % p, Nat.mod_lt _ hp.pos, (ω ^ p) ^ (y * e), ?_, ?_⟩
  · rw [← pow_mul, ← pow_mul, show p * (y * e * N) = N * p * (y * e) by ring, pow_mul,
      hω.pow_eq_one, one_pow]
  · rw [pow_eq_pow_of_modEq hordζ (Nat.mod_modEq (x * e) p), ← pow_mul, ← pow_mul, ← pow_add]
    apply pow_eq_pow_of_modEq hord
    have := Nat.ModEq.mul_right e hxy
    rw [one_mul] at this
    rw [show p * (y * e) + N * (x * e) = (N * x + p * y) * e by ring]
    exact this.symm

/-- A multiset of `Np`-th roots of unity is `∑_{b<p} f_b (ω ^ N) ^ b` with `f_b` multisets of `N`-th
roots of unity. -/
theorem exists_decomposition {N p : ℕ} (hp : p.Prime) (hN : 0 < N) (hpN : ¬p ∣ N) {ω : ℂ}
    (hω : IsPrimitiveRoot ω (N * p)) {S : Multiset ℂ} (hz : ∀ z ∈ S, z ^ (N * p) = 1) :
    ∃ f : ℕ → Multiset ℂ, S = ∑ b ∈ range p, (f b).map (· * (ω ^ N) ^ b) ∧
      ∀ b, ∀ c ∈ f b, c ^ N = 1 := by
  classical
  have : ∀ z : ℂ, ∃ bc : ℕ × ℂ, z ^ (N * p) = 1 →
      bc.1 < p ∧ bc.2 ^ N = 1 ∧ z = bc.2 * (ω ^ N) ^ bc.1 := by
    intro z
    by_cases h : z ^ (N * p) = 1
    · obtain ⟨b, hb, c, hc, hzc⟩ := exists_class hp hN hpN hω h
      exact ⟨(b, c), fun _ => ⟨hb, hc, hzc⟩⟩
    · exact ⟨(0, 1), fun h' => absurd h' h⟩
  choose g hg using this
  refine ⟨fun b => (S.filter (fun z => (g z).1 = b)).map (fun z => (g z).2), ?_, ?_⟩
  · conv_lhs => rw [multiset_eq_sum_filter S (fun z => (g z).1) p (fun z hzS => (hg z (hz z hzS)).1)]
    refine sum_congr rfl (fun b _ => ?_)
    rw [Multiset.map_map]
    symm
    calc _ = (S.filter (fun z => (g z).1 = b)).map (fun z => z) :=
          Multiset.map_congr rfl (fun z hz' => by
            have h1 := Multiset.mem_filter.mp hz'
            simp only [Function.comp_apply]
            rw [← h1.2]
            exact ((hg z (hz z h1.1)).2.2).symm)
      _ = _ := Multiset.map_id' _
  · intro b c hc
    obtain ⟨z, hz', rfl⟩ := Multiset.mem_map.mp hc
    exact (hg z (hz z (Multiset.mem_filter.mp hz').1)).2.1

/-- In a relation `∑_{b<p} f_b (ω ^ N) ^ b = 0` with `f_b` multisets of `N`-th roots of unity, all
`f_b` have the same sum. -/
theorem sum_eq_of_decomposition {N p : ℕ} (hp : p.Prime) (hN : 0 < N) (hpN : ¬p ∣ N) {ω : ℂ}
    (hω : IsPrimitiveRoot ω (N * p)) {f : ℕ → Multiset ℂ} (hf : ∀ b, ∀ c ∈ f b, c ^ N = 1)
    (h0 : ∑ b ∈ range p, ((f b).map (· * (ω ^ N) ^ b)).sum = 0) {i j : ℕ} (hi : i < p)
    (hj : j < p) : (f i).sum = (f j).sum := by
  have hη : IsPrimitiveRoot (ω ^ p) N := hω.pow (Nat.mul_pos hN hp.pos) (mul_comm N p)
  have : NeZero N := ⟨hN.ne'⟩
  have : ∀ c : ℂ, ∃ k : ℕ, c ^ N = 1 → (ω ^ p) ^ k = c := by
    intro c
    by_cases h : c ^ N = 1
    · obtain ⟨k, -, hk⟩ := hη.eq_pow_of_pow_eq_one h
      exact ⟨k, fun _ => hk⟩
    · exact ⟨0, fun h' => absurd h' h⟩
  choose k hk using this
  let A : ℕ → ℚ[X] := fun b => ((f b).map (fun c => (X : ℚ[X]) ^ k c)).sum
  have hA : ∀ b, aeval (ω ^ p) (A b) = (f b).sum := by
    intro b
    simp only [A, map_multiset_sum, Multiset.map_map, Function.comp_def, map_pow, aeval_X]
    conv_rhs => rw [← Multiset.map_id' (f b)]
    exact congrArg Multiset.sum (Multiset.map_congr rfl (fun c hc => hk c (hf b c hc)))
  have hsum : ∑ b ∈ range p, aeval (ω ^ p) (A b) * ω ^ (N * b) = 0 := by
    rw [← h0]
    refine sum_congr rfl (fun b _ => ?_)
    rw [hA, Multiset.sum_map_mul_right, Multiset.map_id', pow_mul]
  rw [← hA, ← hA]
  exact coeff_eq_of_sum_eq_zero hp hpN hN hω A hsum hi hj

/-- In a minimal relation `S = ∑_b f_b ζ ^ b` that does not lie in a single class, no nonempty
sub-multiset of a class `f_b` has sum zero. -/
lemma sub_eq_zero_of_class {N p : ℕ} {ζ : ℂ} {S : Multiset ℂ} (hS : IsMinimal S)
    {f : ℕ → Multiset ℂ} (hSf : S = ∑ b ∈ range p, (f b).map (· * ζ ^ b))
    (hf : ∀ b, ∀ c ∈ f b, c ^ N = 1) (hcoset : ¬∀ z ∈ S, ∀ w ∈ S, z ^ N = w ^ N) :
    ∀ b ∈ range p, ∀ T ≤ f b, T.sum = 0 → T = 0 := by
  have hle : ∀ b ∈ range p, (f b).map (· * ζ ^ b) ≤ S := by
    intro b hb
    rw [hSf]
    exact single_le_sum (f := fun b => (f b).map (· * ζ ^ b)) (fun _ _ => Multiset.zero_le _) hb
  intro b hb T hT hT0
  have hle' : T.map (· * ζ ^ b) ≤ S := (Multiset.map_le_map hT).trans (hle b hb)
  have hs : (T.map (· * ζ ^ b)).sum = 0 := by
    rw [Multiset.sum_map_mul_right, Multiset.map_id', hT0, zero_mul]
  rcases hS.2.2 _ hle' hs with h | h
  · exact Multiset.map_eq_zero.mp h
  · exfalso
    apply hcoset
    intro z hz' w hw
    rw [← h] at hz' hw
    obtain ⟨c, hc, rfl⟩ := Multiset.mem_map.mp hz'
    obtain ⟨d, hd, rfl⟩ := Multiset.mem_map.mp hw
    rw [mul_pow, mul_pow, hf b c (Multiset.mem_of_le hT hc), hf b d (Multiset.mem_of_le hT hd)]

/-- If `f` has sum `v` and no nonempty sub-multiset of `f` has sum zero, then `{v} + (-f)` is a
minimal relation. -/
lemma isMinimal_cons_neg {f : Multiset ℂ} {v : ℂ} (hsum : f.sum = v)
    (hsub : ∀ T ≤ f, T.sum = 0 → T = 0) : IsMinimal (v ::ₘ f.map Neg.neg) := by
  set W := f.map Neg.neg with hWdef
  have hWsum : W.sum = -v := by rw [hWdef, Multiset.sum_map_neg', hsum]
  have hW : ∀ U ≤ W, U.sum = 0 → U = 0 := by
    intro U hU hU0
    have h1 : U.map Neg.neg ≤ f := by
      have := Multiset.map_le_map (f := Neg.neg) hU
      rwa [hWdef, Multiset.map_map, show (Neg.neg ∘ Neg.neg : ℂ → ℂ) = id from
        funext fun x => neg_neg x, Multiset.map_id] at this
    have h2 := hsub _ h1 (by rw [Multiset.sum_map_neg', hU0, neg_zero])
    exact Multiset.map_eq_zero.mp h2
  refine ⟨Multiset.cons_ne_zero, by rw [Multiset.sum_cons, hWsum, add_neg_cancel], ?_⟩
  intro U hU hU0
  by_cases hvU : v ∈ U
  · right
    set U' := U.erase v
    have hU' : U' ≤ W := by
      have := Multiset.erase_le_erase v hU
      rwa [Multiset.erase_cons_head] at this
    have hUU : U = v ::ₘ U' := (Multiset.cons_erase hvU).symm
    have hU'sum : U'.sum = -v := by
      rw [hUU, Multiset.sum_cons] at hU0
      linear_combination hU0
    have hrest : (W - U').sum = 0 := by
      have := congrArg Multiset.sum (tsub_add_cancel_of_le hU')
      rw [Multiset.sum_add, hU'sum, hWsum] at this
      linear_combination this
    have h0 := hW _ (Multiset.sub_le_self _ _) hrest
    have : W = U' := le_antisymm (tsub_eq_zero_iff_le.mp h0) hU'
    rw [hUU, this]
  · left
    exact hW U ((Multiset.le_cons_of_notMem hvU).mp hU) hU0

/-- **Lemma 3 of Poonen and Rubinstein.** -/
theorem structure_of_minimal {N p : ℕ} (hp : p.Prime) (hN : 0 < N) (hpN : ¬p ∣ N) {ω : ℂ}
    (hω : IsPrimitiveRoot ω (N * p)) {S : Multiset ℂ} (hS : IsMinimal S)
    (hz : ∀ z ∈ S, z ^ (N * p) = 1) (hcoset : ¬∀ z ∈ S, ∀ w ∈ S, z ^ N = w ^ N)
    (hcard : Multiset.card S < 2 * p) :
    ∃ f : ℕ → Multiset ℂ, ∃ v : ℂ, v ^ N = 1 ∧
      S = ∑ b ∈ range p, (f b).map (· * (ω ^ N) ^ b) ∧ (∀ b, ∀ c ∈ f b, c ^ N = 1) ∧
      (∀ b ∈ range p, (f b).sum = v) ∧ (∃ b ∈ range p, f b = {v}) ∧
      ∀ b ∈ range p, IsMinimal (v ::ₘ (f b).map Neg.neg) := by
  obtain ⟨f, hSf, hf⟩ := exists_decomposition hp hN hpN hω hz
  have hsum0 : ∑ b ∈ range p, ((f b).map (· * (ω ^ N) ^ b)).sum = 0 := by
    rw [← sum_of_sum, ← hSf]
    exact hS.2.1
  have hv := fun i (hi : i ∈ range p) j (hj : j ∈ range p) =>
    sum_eq_of_decomposition hp hN hpN hω hf hsum0 (mem_range.mp hi) (mem_range.mp hj)
  have hsub := sub_eq_zero_of_class hS hSf hf hcoset
  -- Some class has at most one element.
  obtain ⟨b0, hb0, hcard0⟩ : ∃ b ∈ range p, Multiset.card (f b) < 2 := by
    by_contra h
    push Not at h
    have hc : Multiset.card S = ∑ b ∈ range p, Multiset.card (f b) := by
      rw [hSf, Multiset.card_sum]
      simp
    have : 2 * p ≤ Multiset.card S := by
      rw [hc]
      calc 2 * p = ∑ _b ∈ range p, 2 := by simp [mul_comm]
        _ ≤ _ := sum_le_sum h
    omega
  -- It is not empty.
  have hne : f b0 ≠ 0 := by
    intro h0
    apply hS.1
    rw [hSf]
    refine sum_eq_zero (fun b hb => ?_)
    have : (f b).sum = 0 := by rw [hv b hb b0 hb0, h0, Multiset.sum_zero]
    rw [hsub b hb (f b) le_rfl this, Multiset.map_zero]
  obtain ⟨v, hfv⟩ : ∃ v, f b0 = {v} := by
    apply Multiset.card_eq_one.mp
    have := Multiset.card_pos.mpr hne
    omega
  have hvN : v ^ N = 1 := hf b0 v (by rw [hfv]; exact Multiset.mem_singleton_self v)
  have hsumv : ∀ b ∈ range p, (f b).sum = v := by
    intro b hb
    rw [hv b hb b0 hb0, hfv, Multiset.sum_singleton]
  exact ⟨f, v, hvN, hSf, hf, hsumv, ⟨b0, hb0, hfv⟩,
    fun b hb => isMinimal_cons_neg (hsumv b hb) (hsub b hb)⟩

/-! ### Rotations and common sub-multisets -/

lemma map_mul_map_mul (T : Multiset ℂ) {a b : ℂ} (h : a * b = 1) :
    (T.map (· * a)).map (· * b) = T := by
  rw [Multiset.map_map]
  conv_rhs => rw [← Multiset.map_id' T]
  exact Multiset.map_congr rfl (fun x _ => by simp only [Function.comp_apply]; rw [mul_assoc, h, mul_one])

lemma sum_map_mul (T : Multiset ℂ) (a : ℂ) : (T.map (· * a)).sum = T.sum * a := by
  rw [Multiset.sum_map_mul_right, Multiset.map_id']

/-- A rotation of a minimal relation is minimal. -/
lemma IsMinimal.map_mul {S : Multiset ℂ} (hS : IsMinimal S) {u : ℂ} (hu : u ≠ 0) :
    IsMinimal (S.map (· * u)) := by
  refine ⟨fun h => hS.1 (Multiset.map_eq_zero.mp h), by rw [sum_map_mul, hS.2.1, zero_mul],
    fun T hT hT0 => ?_⟩
  have h1 : T.map (· * u⁻¹) ≤ S := by
    have := Multiset.map_le_map (f := (· * u⁻¹)) hT
    rwa [map_mul_map_mul S (mul_inv_cancel₀ hu)] at this
  have h2 : (T.map (· * u⁻¹)).sum = 0 := by rw [sum_map_mul, hT0, zero_mul]
  have h3 := map_mul_map_mul T (inv_mul_cancel₀ hu)
  rcases hS.2.2 _ h1 h2 with h | h
  · left; rw [← h3, h, Multiset.map_zero]
  · right; rw [← h3, h]

/-- If `S = ∑_b f_b ζ ^ b` is minimal and `g_b ≤ f_b` all have the same sum, then `∑_b g_b ζ ^ b` is
`0` or `S`. -/
lemma eq_of_common_sum {p : ℕ} (hp : 1 < p) {ζ : ℂ} (hζ : IsPrimitiveRoot ζ p) {S : Multiset ℂ}
    (hS : IsMinimal S) {f g : ℕ → Multiset ℂ} (hSf : S = ∑ b ∈ range p, (f b).map (· * ζ ^ b))
    (hg : ∀ b ∈ range p, g b ≤ f b) {c : ℂ} (hc : ∀ b ∈ range p, (g b).sum = c) :
    ∑ b ∈ range p, (g b).map (· * ζ ^ b) = 0 ∨ ∑ b ∈ range p, (g b).map (· * ζ ^ b) = S := by
  apply hS.2.2
  · rw [hSf]
    exact sum_le_sum (fun b hb => Multiset.map_le_map (hg b hb))
  · rw [sum_of_sum, sum_congr rfl (fun b hb => by rw [sum_map_mul, hc b hb]), ← mul_sum,
      hζ.geom_sum_eq_zero hp, mul_zero]

/-- The relation `R_p` rotated by `u`. -/
def rotR (p : ℕ) (ζ u : ℂ) : Multiset ℂ := ∑ b ∈ range p, {u * ζ ^ b}

lemma sum_singleton_map (p : ℕ) (ζ u : ℂ) :
    ∑ b ∈ range p, ({u} : Multiset ℂ).map (· * ζ ^ b) = rotR p ζ u := by
  simp [rotR]

/-- **Lemma 2 of Poonen and Rubinstein.** For an odd prime `p`, a minimal relation among the
`2p`-th roots of unity is a rotation of `R_2` or of `R_p`. -/
theorem minimal_two_p {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) {ω : ℂ}
    (hω : IsPrimitiveRoot ω (2 * p)) {S : Multiset ℂ} (hS : IsMinimal S)
    (hz : ∀ z ∈ S, z ^ (2 * p) = 1) : (∃ u, S = {u, -u}) ∨ ∃ u, S = rotR p (ω ^ 2) u := by
  have hpN : ¬p ∣ 2 := fun h => hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h)
  obtain ⟨f, hSf, hf⟩ := exists_decomposition hp two_pos hpN hω hz
  have hζ : IsPrimitiveRoot (ω ^ 2) p := hω.pow (Nat.mul_pos two_pos hp.pos) rfl
  have hpm : ∀ b, ∀ c ∈ f b, c = 1 ∨ c = -1 := fun b c hc => sq_eq_one_iff.mp (hf b c hc)
  have hle : ∀ b ∈ range p, (f b).map (· * (ω ^ 2) ^ b) ≤ S := by
    intro b hb
    rw [hSf]
    exact single_le_sum (f := fun b => (f b).map (· * (ω ^ 2) ^ b))
      (fun _ _ => Multiset.zero_le _) hb
  have hne : (1 : ℂ) ≠ -1 := by norm_num
  have hrotR : ∀ u, rotR p (ω ^ 2) u ≠ 0 := by
    intro u h
    have : ({u * (ω ^ 2) ^ 0} : Multiset ℂ) ≤ rotR p (ω ^ 2) u :=
      single_le_sum (f := fun b => ({u * (ω ^ 2) ^ b} : Multiset ℂ))
        (fun _ _ => Multiset.zero_le _) (mem_range.mpr hp.pos)
    rw [h] at this
    exact Multiset.singleton_ne_zero _ (le_antisymm this (Multiset.zero_le _))
  by_cases hA : ∃ b ∈ range p, (1 : ℂ) ∈ f b ∧ (-1 : ℂ) ∈ f b
  · obtain ⟨b, hb, h1, h2⟩ := hA
    left
    refine ⟨(ω ^ 2) ^ b, ?_⟩
    have hT : ({1, -1} : Multiset ℂ) ≤ f b := by
      rw [Multiset.le_iff_subset (by simp [hne])]
      intro x hx
      simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at hx
      rcases hx with rfl | rfl <;> assumption
    have hle' := (Multiset.map_le_map (f := (· * (ω ^ 2) ^ b)) hT).trans (hle b hb)
    rcases hS.2.2 _ hle' (by simp) with h | h
    · simp at h
    · rw [← h]
      simp
  push Not at hA
  by_cases hB : ∀ b ∈ range p, (1 : ℂ) ∈ f b
  · right
    refine ⟨1, ?_⟩
    rcases eq_of_common_sum hp.one_lt hζ hS hSf (g := fun _ => {1})
      (fun b hb => Multiset.singleton_le.mpr (hB b hb)) (c := 1)
      (fun b _ => Multiset.sum_singleton _) with h | h
    · exact absurd (by rw [← h, sum_singleton_map]) (hrotR 1)
    · rw [← h, sum_singleton_map]
  by_cases hC : ∀ b ∈ range p, (-1 : ℂ) ∈ f b
  · right
    refine ⟨-1, ?_⟩
    rcases eq_of_common_sum hp.one_lt hζ hS hSf (g := fun _ => {-1})
      (fun b hb => Multiset.singleton_le.mpr (hC b hb)) (c := -1)
      (fun b _ => Multiset.sum_singleton _) with h | h
    · exact absurd (by rw [← h, sum_singleton_map]) (hrotR (-1))
    · rw [← h, sum_singleton_map]
  exfalso
  push Not at hB hC
  obtain ⟨b1, hb1, h1⟩ := hB
  obtain ⟨b2, hb2, h2⟩ := hC
  have hsum0 : ∑ b ∈ range p, ((f b).map (· * (ω ^ 2) ^ b)).sum = 0 := by
    rw [← sum_of_sum, ← hSf]
    exact hS.2.1
  have hv : ∀ i ∈ range p, ∀ j ∈ range p, (f i).sum = (f j).sum := fun i hi j hj =>
    sum_eq_of_decomposition hp two_pos hpN hω hf hsum0 (mem_range.mp hi) (mem_range.mp hj)
  -- A class without `1` is `-1` repeated; a class without `-1` is `1` repeated.
  have hneg : ∀ b, (1 : ℂ) ∉ f b → (f b).sum = -(Multiset.card (f b) : ℂ) := by
    intro b hb
    have := Multiset.eq_replicate_card.mpr
      (fun c hc => (hpm b c hc).resolve_left (fun h => hb (h ▸ hc)))
    rw [this, Multiset.sum_replicate, Multiset.card_replicate, nsmul_eq_mul, mul_neg_one]
  have hpos : ∀ b, (-1 : ℂ) ∉ f b → (f b).sum = (Multiset.card (f b) : ℂ) := by
    intro b hb
    have := Multiset.eq_replicate_card.mpr
      (fun c hc => (hpm b c hc).resolve_right (fun h => hb (h ▸ hc)))
    rw [this, Multiset.sum_replicate, Multiset.card_replicate, nsmul_eq_mul, mul_one]
  have hv0 : (f b1).sum = 0 := by
    have e := hv b1 hb1 b2 hb2
    rw [hneg b1 h1, hpos b2 h2] at e
    have : ((Multiset.card (f b1) + Multiset.card (f b2) : ℕ) : ℂ) = 0 := by
      push_cast; linear_combination -e
    have := Nat.cast_eq_zero.mp this
    rw [hneg b1 h1]
    simp [show Multiset.card (f b1) = 0 by omega]
  have hall : ∀ b ∈ range p, f b = 0 := by
    intro b hb
    have h0 : (f b).sum = 0 := by rw [hv b hb b1 hb1, hv0]
    by_cases h1b : (1 : ℂ) ∈ f b
    · rw [hpos b (hA b hb h1b)] at h0
      exact Multiset.card_eq_zero.mp (by exact_mod_cast h0)
    · rw [hneg b h1b, neg_eq_zero] at h0
      exact Multiset.card_eq_zero.mp (by exact_mod_cast h0)
  apply hS.1
  rw [hSf]
  exact sum_eq_zero (fun b hb => by rw [hall b hb, Multiset.map_zero])

end PolygonLines
