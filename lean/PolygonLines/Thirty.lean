import PolygonLines.SixthRoots

/-!
# No minimal relation of weight 10 to 12 among the 30th roots of unity

This is Case 2 of the proof of Theorem 3 of Poonen and Rubinstein. Let `S` be a minimal relation among
the 30th roots of unity that does not lie in a single class `μ_6 ζ_5 ^ b`. Write
`S = ∑_{b<5} f_b ζ_5 ^ b` with multisets `f_b` of sixth roots of unity, all with the same sum `c`. If
the weight of `S` is between 10 and 12, there is a contradiction:

* `c = 0`: every `f_b` is empty.
* `c` is a sixth root of unity `v`: every `f_b` is `{v}` or `{vε, vε⁵}` (`sum_one`), so the weight is at
  most 10, and if it is 10, all `f_b` contain `vε`, which gives the proper subrelation `vε R_5`.
* Otherwise all `f_b` have at least two elements and one of them has exactly two, `{a, a ε ^ k}`. Then
  `c` is `2a`, `a(1 + ε)`, or (after renaming `a`) one of the cases above. For `c = 2a` and
  `c = a(1 + ε)`, the facts of `SixthRoots` give `g_b ≤ f_b` with the same sum, `{a}` or `{aε, aε⁵}`,
  and `∑_b g_b ζ_5 ^ b` is a proper subrelation (of type `R_5` or `(R_5 : R_3)`).
-/

namespace PolygonLines

open Finset

section scaling

variable {f : Multiset ℂ} {a : ℂ}

lemma mem_scaled_iff (ha : a ≠ 0) {x : ℂ} : x ∈ f.map (· * a⁻¹) ↔ x * a ∈ f := by
  constructor
  · intro hx
    obtain ⟨c, hc, rfl⟩ := Multiset.mem_map.mp hx
    rwa [inv_mul_cancel_right₀ ha]
  · intro hx
    exact Multiset.mem_map.mpr ⟨x * a, hx, mul_inv_cancel_right₀ ha x⟩

lemma le_of_le_scaled (ha : a ≠ 0) {T : Multiset ℂ} (hT : T ≤ f.map (· * a⁻¹)) :
    T.map (· * a) ≤ f := by
  have := Multiset.map_le_map (f := (· * a)) hT
  rwa [map_mul_map_mul f (inv_mul_cancel₀ ha)] at this

lemma pow_scaled (ha : a ^ 6 = 1) (hf : ∀ c ∈ f, c ^ 6 = 1) : ∀ z ∈ f.map (· * a⁻¹), z ^ 6 = 1 := by
  intro z hz
  obtain ⟨c, hc, rfl⟩ := Multiset.mem_map.mp hz
  rw [mul_pow, inv_pow, ha, hf c hc, inv_one, one_mul]

lemma sub_scaled (ha : a ≠ 0) (hsub : ∀ T ≤ f, T.sum = 0 → T = 0) :
    ∀ T ≤ f.map (· * a⁻¹), T.sum = 0 → T = 0 := by
  intro T hT h0
  have := hsub _ (le_of_le_scaled ha hT) (by rw [sum_map_mul, h0, zero_mul])
  exact Multiset.map_eq_zero.mp this

end scaling

theorem no_minimal_thirty {ω : ℂ} (hω : IsPrimitiveRoot ω (6 * 5)) {S : Multiset ℂ}
    (hS : IsMinimal S) (hz : ∀ z ∈ S, z ^ (6 * 5) = 1)
    (hcoset : ¬∀ z ∈ S, ∀ w ∈ S, z ^ 6 = w ^ 6) (h10 : 10 ≤ Multiset.card S)
    (h12 : Multiset.card S ≤ 12) : False := by
  have hp : Nat.Prime 5 := Nat.prime_five
  obtain ⟨f, hSf, hf⟩ := exists_decomposition hp (by norm_num) (by norm_num) hω hz
  have hζ : IsPrimitiveRoot (ω ^ 6) 5 := hω.pow (by norm_num) rfl
  have hε : IsPrimitiveRoot (ω ^ 5) 6 := hω.pow (by norm_num) (by norm_num)
  set ε := ω ^ 5 with hεdef
  have hq := sq_eq_sub_one hε
  have e3 : ε ^ 3 = -1 := by linear_combination (ε + 1) * hq
  have e4 : ε ^ 4 = -ε := by linear_combination (ε ^ 2 + ε) * hq
  have e5 : ε ^ 5 = 1 - ε := by linear_combination (ε ^ 3 + ε ^ 2 - 1) * hq
  have hsum0 : ∑ b ∈ range 5, ((f b).map (· * (ω ^ 6) ^ b)).sum = 0 := by
    rw [← sum_of_sum, ← hSf]
    exact hS.2.1
  have hv : ∀ b ∈ range 5, (f b).sum = (f 0).sum := fun b hb =>
    sum_eq_of_decomposition hp (by norm_num) (by norm_num) hω hf hsum0 (mem_range.mp hb)
      (by norm_num)
  have hsub := sub_eq_zero_of_class hS hSf hf hcoset
  have hcard5 : Multiset.card S = Multiset.card (f 0) + Multiset.card (f 1) +
      Multiset.card (f 2) + Multiset.card (f 3) + Multiset.card (f 4) := by
    rw [hSf, Multiset.card_sum]
    simp [sum_range_succ]
  -- A common sub-multiset of the classes gives a contradiction.
  have common : ∀ g : ℕ → Multiset ℂ, (∀ b ∈ range 5, g b ≤ f b) → g 0 ≠ 0 →
      (∀ b ∈ range 5, (g b).sum = (g 0).sum) →
      ∑ b ∈ range 5, Multiset.card (g b) < Multiset.card S → False := by
    intro g hg hg0 hgs hlt
    have hcg : Multiset.card (∑ b ∈ range 5, (g b).map (· * (ω ^ 6) ^ b)) =
        ∑ b ∈ range 5, Multiset.card (g b) := by
      rw [Multiset.card_sum]
      simp
    rcases eq_of_common_sum (by norm_num) hζ hS hSf hg hgs with h | h
    · have : 0 < ∑ b ∈ range 5, Multiset.card (g b) :=
        lt_of_lt_of_le (Multiset.card_pos.mpr hg0)
          (single_le_sum (f := fun b => Multiset.card (g b)) (fun _ _ => Nat.zero_le _)
            (by simp))
      rw [← hcg, h] at this
      simp at this
    · rw [← h, hcg] at hlt
      exact lt_irrefl _ hlt
  have hzero : (f 0).sum = 0 → False := by
    intro h0
    apply hS.1
    rw [hSf]
    refine sum_eq_zero (fun b hb => ?_)
    rw [hsub b hb (f b) le_rfl (by rw [hv b hb, h0]), Multiset.map_zero]
  -- The common sum is a sixth root of unity.
  have hroot : ∀ v : ℂ, v ^ 6 = 1 → (f 0).sum = v → False := by
    intro v hv6 hfv
    have hv0 : v ≠ 0 := by rintro rfl; norm_num at hv6
    have key : ∀ b ∈ range 5,
        Multiset.card (f b) ≤ 2 ∧ (2 ≤ Multiset.card (f b) → ε * v ∈ f b) := by
      intro b hb
      have h := sum_one hε (pow_scaled hv6 (hf b))
        (by rw [sum_map_mul, hv b hb, hfv, mul_inv_cancel₀ hv0]) (sub_scaled hv0 (hsub b hb))
      rw [Multiset.card_map] at h
      exact ⟨h.1, fun h2 => (mem_scaled_iff hv0).mp (h.2 h2)⟩
    have k0 := (key 0 (by simp)).1
    have k1 := (key 1 (by simp)).1
    have k2 := (key 2 (by simp)).1
    have k3 := (key 3 (by simp)).1
    have k4 := (key 4 (by simp)).1
    have hall : ∀ b ∈ range 5, 2 ≤ Multiset.card (f b) := by
      intro b hb
      have : b < 5 := mem_range.mp hb
      interval_cases b <;> omega
    exact common (fun _ => {ε * v})
      (fun b hb => Multiset.singleton_le.mpr ((key b hb).2 (hall b hb)))
      (Multiset.singleton_ne_zero _) (fun _ _ => rfl) (by simp; omega)
  -- Every class has at least two elements.
  have hge2 : ∀ b ∈ range 5, 2 ≤ Multiset.card (f b) := by
    intro b hb
    by_contra hlt
    rcases (by omega : Multiset.card (f b) = 0 ∨ Multiset.card (f b) = 1) with h | h
    · exact hzero (by rw [← hv b hb, Multiset.card_eq_zero.mp h, Multiset.sum_zero])
    · obtain ⟨v, hfv⟩ := Multiset.card_eq_one.mp h
      have hv6 := hf b v (by rw [hfv]; exact Multiset.mem_singleton_self v)
      exact hroot v hv6 (by rw [← hv b hb, hfv, Multiset.sum_singleton])
  have g0 := hge2 0 (by simp)
  have g1 := hge2 1 (by simp)
  have g2 := hge2 2 (by simp)
  have g3 := hge2 3 (by simp)
  have g4 := hge2 4 (by simp)
  -- The subrelation of type `(R_5 : R_3)`.
  have finish : ∀ a : ℂ, a ≠ 0 → ∀ b1 ∈ range 5, ({ε * a, ε ^ 5 * a} : Multiset ℂ) ≤ f b1 →
      (∀ b ∈ range 5, b ≠ b1 → a ∈ f b) → False := by
    intro a ha0 b1 hb1 hle hother
    let g : ℕ → Multiset ℂ := fun b => if b = b1 then {ε * a, ε ^ 5 * a} else {a}
    have hgs : ∀ b, (g b).sum = a := by
      intro b
      simp only [g]
      split_ifs
      · simp only [Multiset.insert_eq_cons, Multiset.sum_cons, Multiset.sum_singleton]
        rw [e5]
        ring
      · exact Multiset.sum_singleton a
    refine common g (fun b hb => ?_) ?_ (fun b _ => by rw [hgs b, hgs 0]) ?_
    · simp only [g]
      split_ifs with h
      · rw [h]
        exact hle
      · exact Multiset.singleton_le.mpr (hother b hb h)
    · simp only [g]
      split_ifs <;> simp
    · have hcg : ∀ b, Multiset.card (g b) = 1 + if b = b1 then 1 else 0 := by
        intro b
        simp only [g]
        split_ifs <;> simp
      rw [sum_congr rfl (fun b _ => hcg b), sum_add_distrib, sum_ite_eq']
      simp only [hb1, ite_true, sum_const, card_range, smul_eq_mul]
      omega
  -- The case `c = 2a`.
  have case2 : ∀ a : ℂ, a ^ 6 = 1 → (f 0).sum = 2 * a → False := by
    intro a ha6 hfa
    have ha0 : a ≠ 0 := by rintro rfl; norm_num at ha6
    have hle4 : ∀ b ∈ range 5, Multiset.card (f b) ≤ 4 := by
      intro b hb
      have : b < 5 := mem_range.mp hb
      interval_cases b <;> omega
    have key : ∀ b ∈ range 5, a ∈ f b ∨
        (Multiset.card (f b) = 4 ∧ ({ε * a, ε ^ 5 * a} : Multiset ℂ) ≤ f b) := by
      intro b hb
      rcases sum_two hε (pow_scaled ha6 (hf b))
        (by rw [sum_map_mul, hv b hb, hfa]; exact mul_inv_cancel_right₀ ha0 2)
        (by rw [Multiset.card_map]; exact hle4 b hb) with h | ⟨h4, hle⟩
      · left
        simpa using (mem_scaled_iff ha0).mp h
      · right
        refine ⟨by rwa [Multiset.card_map] at h4, ?_⟩
        simpa using le_of_le_scaled ha0 hle
    by_cases hall : ∀ b ∈ range 5, a ∈ f b
    · exact common (fun _ => {a}) (fun b hb => Multiset.singleton_le.mpr (hall b hb))
        (Multiset.singleton_ne_zero _) (fun _ _ => rfl) (by simp; omega)
    push Not at hall
    obtain ⟨b1, hb1, hab1⟩ := hall
    obtain ⟨h4, hle⟩ := (key b1 hb1).resolve_left hab1
    refine finish a ha0 b1 hb1 hle (fun b hb hne => (key b hb).resolve_right ?_)
    rintro ⟨h4', -⟩
    have : b < 5 := mem_range.mp hb
    have : b1 < 5 := mem_range.mp hb1
    interval_cases b <;> interval_cases b1 <;> omega
  -- The case `c = a (1 + ε)`.
  have case1 : ∀ a : ℂ, a ^ 6 = 1 → (f 0).sum = a * (1 + ε) → False := by
    intro a ha6 hfa
    have ha0 : a ≠ 0 := by rintro rfl; norm_num at ha6
    have key : ∀ b ∈ range 5, (a ∈ f b ∨ ε * a ∈ f b) ∧
        (Multiset.card (f b) = 2 → a ∈ f b ∧ ε * a ∈ f b) ∧
        (Multiset.card (f b) = 3 → a ∉ f b → ({ε * a, ε ^ 5 * a} : Multiset ℂ) ≤ f b) := by
      intro b hb
      obtain ⟨h1, h2, h3⟩ := sum_one_add hε (pow_scaled ha6 (hf b))
        (by rw [sum_map_mul, hv b hb, hfa, mul_comm a, mul_inv_cancel_right₀ ha0])
      have m1 : (1 : ℂ) ∈ (f b).map (· * a⁻¹) ↔ a ∈ f b := by rw [mem_scaled_iff ha0, one_mul]
      have mε : ε ∈ (f b).map (· * a⁻¹) ↔ ε * a ∈ f b := mem_scaled_iff ha0
      rw [Multiset.card_map] at h2 h3
      refine ⟨?_, fun hc => ?_, fun hc hna => ?_⟩
      · rcases h1 with h | h
        · exact Or.inl (m1.mp h)
        · exact Or.inr (mε.mp h)
      · obtain ⟨x, y⟩ := h2 hc
        exact ⟨m1.mp x, mε.mp y⟩
      · simpa using le_of_le_scaled ha0 (h3 hc (fun h => hna (m1.mp h)))
    by_cases hall : ∀ b ∈ range 5, a ∈ f b
    · exact common (fun _ => {a}) (fun b hb => Multiset.singleton_le.mpr (hall b hb))
        (Multiset.singleton_ne_zero _) (fun _ _ => rfl) (by simp; omega)
    by_cases hallε : ∀ b ∈ range 5, ε * a ∈ f b
    · exact common (fun _ => {ε * a}) (fun b hb => Multiset.singleton_le.mpr (hallε b hb))
        (Multiset.singleton_ne_zero _) (fun _ _ => rfl) (by simp; omega)
    push Not at hall hallε
    obtain ⟨b1, hb1, h1⟩ := hall
    obtain ⟨b2, hb2, h2⟩ := hallε
    have hab2 : a ∈ f b2 := ((key b2 hb2).1).resolve_right h2
    have hn1 : Multiset.card (f b1) ≠ 2 := fun hc => h1 ((key b1 hb1).2.1 hc).1
    have hn2 : Multiset.card (f b2) ≠ 2 := fun hc => h2 ((key b2 hb2).2.1 hc).2
    have hne : b1 ≠ b2 := by rintro rfl; exact h1 hab2
    have hb1' : b1 < 5 := mem_range.mp hb1
    have hb2' : b2 < 5 := mem_range.mp hb2
    have hc1 : Multiset.card (f b1) = 3 := by
      interval_cases b1 <;> interval_cases b2 <;> omega
    refine finish a ha0 b1 hb1 ((key b1 hb1).2.2 hc1 h1) (fun b hb hb1'' => ?_)
    by_cases hb2'' : b = b2
    · rw [hb2'']
      exact hab2
    · have hb' : b < 5 := mem_range.mp hb
      have hc : Multiset.card (f b) = 2 := by
        interval_cases b <;> interval_cases b1 <;> interval_cases b2 <;> omega
      exact ((key b hb).2.1 hc).1
  -- A class with exactly two elements.
  obtain ⟨b0, hb0, h2⟩ : ∃ b ∈ range 5, Multiset.card (f b) = 2 := by
    by_contra h
    push Not at h
    have := h 0 (by simp)
    have := h 1 (by simp)
    have := h 2 (by simp)
    have := h 3 (by simp)
    have := h 4 (by simp)
    omega
  obtain ⟨a, a', hfa⟩ := Multiset.card_eq_two.mp h2
  have ha6 : a ^ 6 = 1 := hf b0 a (by rw [hfa]; simp)
  have ha'6 : a' ^ 6 = 1 := hf b0 a' (by rw [hfa]; simp)
  have ha0 : a ≠ 0 := by rintro rfl; norm_num at ha6
  have : NeZero 6 := ⟨by norm_num⟩
  obtain ⟨k, hk, hek⟩ := hε.eq_pow_of_pow_eq_one (ξ := a' * a⁻¹)
    (by rw [mul_pow, inv_pow, ha'6, ha6, inv_one, one_mul])
  have ha' : a' = a * ε ^ k := by rw [hek]; field_simp
  have hc : (f 0).sum = a + a * ε ^ k := by
    rw [← hv b0 hb0, hfa, ha']
    simp
  have hε6 : ε ^ 6 = 1 := hε.pow_eq_one
  interval_cases k
  · exact case2 a ha6 (by rw [hc]; ring)
  · exact case1 a ha6 (by rw [hc]; ring)
  · exact hroot (a * ε) (by rw [mul_pow, ha6, hε6, one_mul]) (by rw [hc, hq]; ring)
  · exact hzero (by rw [hc, e3]; ring)
  · exact hroot (a * ε ^ 5) (by rw [mul_pow, ha6, ← pow_mul, show 5 * 6 = 6 * 5 by rfl, pow_mul,
      hε6, one_pow, one_mul]) (by rw [hc, e4, e5]; ring)
  · exact case1 (a * ε ^ 5) (by rw [mul_pow, ha6, ← pow_mul, show 5 * 6 = 6 * 5 by rfl, pow_mul,
      hε6, one_pow, one_mul]) (by rw [hc]; linear_combination (-a) * hε6)

end PolygonLines
