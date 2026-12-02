import PolygonLines.Relations

/-!
# Small sums of sixth roots of unity

Let `ε` be a primitive sixth root of unity. Then `ε ^ 2 = ε - 1`, so every sixth root of unity is
`1, ε, ε - 1, -1, -ε, 1 - ε`, and `1, ε` are linearly independent over `ℤ`. A multiset of sixth roots
of unity is determined by the numbers `n_0, …, n_5` of copies of `ε ^ k` (`exists_counts`), and its
sum is `(n_0 + n_5 - n_2 - n_3) + (n_1 + n_2 - n_4 - n_5) ε` (`sum_counts`). Each fact below then
becomes a statement about nonnegative integers, which `omega` proves. These are the facts used by
Poonen and Rubinstein to exclude minimal relations of weight 10 to 12 among the 30th roots of unity.
-/

namespace PolygonLines

open Finset

variable {ε : ℂ}

lemma sq_eq_sub_one (hε : IsPrimitiveRoot ε 6) : ε ^ 2 = ε - 1 := by
  have h6 := hε.pow_eq_one
  have h3 : ε ^ 3 ≠ 1 := hε.pow_ne_one_of_pos_of_lt (by norm_num) (by norm_num)
  have h2 : ε ^ 2 ≠ 1 := hε.pow_ne_one_of_pos_of_lt (by norm_num) (by norm_num)
  have e3 : ε ^ 3 + 1 = 0 := by
    have : (ε ^ 3 - 1) * (ε ^ 3 + 1) = 0 := by linear_combination h6
    rcases mul_eq_zero.mp this with h | h
    · exact absurd (sub_eq_zero.mp h) h3
    · exact h
  have : (ε + 1) * (ε ^ 2 - ε + 1) = 0 := by linear_combination e3
  rcases mul_eq_zero.mp this with h | h
  · exact absurd (by rw [eq_neg_of_add_eq_zero_left h]; norm_num) h2
  · linear_combination h

/-- `1` and `ε` are linearly independent over `ℤ`: `ε` is not real. -/
lemma eq_zero_of_add_mul (hε : IsPrimitiveRoot ε 6) {x y : ℤ} (h : (x : ℂ) + y * ε = 0) :
    x = 0 ∧ y = 0 := by
  have hq := sq_eq_sub_one hε
  by_cases hy : y = 0
  · subst hy
    simp only [Int.cast_zero, zero_mul, add_zero, Int.cast_eq_zero] at h
    exact ⟨h, rfl⟩
  · exfalso
    have hy' : (y : ℂ) ≠ 0 := by exact_mod_cast hy
    set r : ℝ := -x / y
    have hε' : ε = (r : ℂ) := by
      simp only [r]
      push_cast
      rw [eq_div_iff hy']
      linear_combination h
    have : ((r ^ 2 - r + 1 : ℝ) : ℂ) = 0 := by
      push_cast
      rw [← hε']
      linear_combination hq
    have : r ^ 2 - r + 1 = 0 := by exact_mod_cast this
    nlinarith [sq_nonneg (r - 1 / 2)]

/-- A multiset of sixth roots of unity is `∑_{k<6} n_k · ε ^ k`. -/
lemma exists_counts (hε : IsPrimitiveRoot ε 6) {M : Multiset ℂ} (hM : ∀ z ∈ M, z ^ 6 = 1) :
    ∃ n : ℕ → ℕ, M = ∑ k ∈ range 6, Multiset.replicate (n k) (ε ^ k) := by
  classical
  have : ∀ z : ℂ, ∃ k : ℕ, z ^ 6 = 1 → k < 6 ∧ ε ^ k = z := by
    intro z
    by_cases h : z ^ 6 = 1
    · obtain ⟨k, hk, e⟩ := hε.eq_pow_of_pow_eq_one h
      exact ⟨k, fun _ => ⟨hk, e⟩⟩
    · exact ⟨0, fun h' => absurd h' h⟩
  choose g hg using this
  refine ⟨fun k => Multiset.card (M.filter (fun z => g z = k)), ?_⟩
  conv_lhs => rw [multiset_eq_sum_filter M g 6 (fun z hz => (hg z (hM z hz)).1)]
  refine sum_congr rfl (fun k _ => ?_)
  apply Multiset.eq_replicate_card.mpr
  intro z hz
  have h1 := Multiset.mem_filter.mp hz
  rw [← (hg z (hM z h1.1)).2, h1.2]

section counts

variable (hε : IsPrimitiveRoot ε 6) {M : Multiset ℂ} {n : ℕ → ℕ}
  (hM : M = ∑ k ∈ range 6, Multiset.replicate (n k) (ε ^ k))
include hε hM

omit hε in
lemma card_counts : Multiset.card M = n 0 + n 1 + n 2 + n 3 + n 4 + n 5 := by
  rw [hM, Multiset.card_sum]
  simp [sum_range_succ]

lemma sum_counts : M.sum = ((n 0 + n 5 - n 2 - n 3 : ℤ) : ℂ) + ((n 1 + n 2 - n 4 - n 5 : ℤ) : ℂ) * ε := by
  have hq := sq_eq_sub_one hε
  rw [hM, sum_of_sum]
  simp only [sum_range_succ, range_zero, sum_empty, Multiset.sum_replicate, nsmul_eq_mul]
  push_cast
  linear_combination ((n 2 : ℂ) + (n 3) * (ε + 1) + (n 4) * ε * (ε + 1) +
    (n 5) * (ε ^ 3 + ε ^ 2 - 1)) * hq

omit hε in
lemma mem_counts {k : ℕ} (hk : 0 < n k) (hk6 : k < 6) : ε ^ k ∈ M := by
  rw [hM, Multiset.mem_sum]
  exact ⟨k, mem_range.mpr hk6, Multiset.mem_replicate.mpr ⟨hk.ne', rfl⟩⟩

/-- The sum condition as two equations between integers. -/
lemma counts_of_sum {x y : ℤ} (h : M.sum = (x : ℂ) + (y : ℂ) * ε) :
    (n 0 + n 5 - n 2 - n 3 : ℤ) = x ∧ (n 1 + n 2 - n 4 - n 5 : ℤ) = y := by
  rw [sum_counts hε hM] at h
  push_cast at h
  have := eq_zero_of_add_mul hε (x := n 0 + n 5 - n 2 - n 3 - x) (y := n 1 + n 2 - n 4 - n 5 - y)
    (by push_cast; linear_combination h)
  omega

lemma pair_le {i j : ℕ} (hij : i ≠ j) (hi6 : i < 6) (hj6 : j < 6) (hi : 0 < n i) (hj : 0 < n j) :
    ({ε ^ i, ε ^ j} : Multiset ℂ) ≤ M := by
  have hne : ε ^ i ≠ ε ^ j := fun h => hij (hε.pow_inj hi6 hj6 h)
  rw [Multiset.le_iff_subset (by simp [hne])]
  intro z hz
  simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at hz
  rcases hz with rfl | rfl
  · exact mem_counts hM hi hi6
  · exact mem_counts hM hj hj6

lemma triple_le {i j k : ℕ} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) (hi6 : i < 6) (hj6 : j < 6)
    (hk6 : k < 6) (hi : 0 < n i) (hj : 0 < n j) (hk : 0 < n k) :
    ({ε ^ i, ε ^ j, ε ^ k} : Multiset ℂ) ≤ M := by
  have h1 : ε ^ i ≠ ε ^ j := fun h => hij (hε.pow_inj hi6 hj6 h)
  have h2 : ε ^ i ≠ ε ^ k := fun h => hik (hε.pow_inj hi6 hk6 h)
  have h3 : ε ^ j ≠ ε ^ k := fun h => hjk (hε.pow_inj hj6 hk6 h)
  rw [Multiset.le_iff_subset (by simp [h1, h2, h3])]
  intro z hz
  simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at hz
  rcases hz with rfl | rfl | rfl
  · exact mem_counts hM hi hi6
  · exact mem_counts hM hj hj6
  · exact mem_counts hM hk hk6

end counts

/-- **Sum `1`.** If no nonempty sub-multiset has sum zero, then `M = {1}` or `M = {ε, ε⁵}`; in
particular `card M ≤ 2`, and `ε ∈ M` if `card M = 2`. -/
lemma sum_one (hε : IsPrimitiveRoot ε 6) {M : Multiset ℂ} (hM : ∀ z ∈ M, z ^ 6 = 1)
    (hsum : M.sum = 1) (hsub : ∀ T ≤ M, T.sum = 0 → T = 0) :
    Multiset.card M ≤ 2 ∧ (2 ≤ Multiset.card M → ε ∈ M) := by
  obtain ⟨n, hn⟩ := exists_counts hε hM
  have hq := sq_eq_sub_one hε
  have hc := card_counts hn
  obtain ⟨hx, hy⟩ := counts_of_sum hε hn (x := 1) (y := 0) (by rw [hsum]; simp)
  -- No pair `{z, -z}` and no rotation of `R_3`.
  have hpair : ∀ i j, i < 6 → j < 6 → i ≠ j → ε ^ i + ε ^ j = 0 → n i = 0 ∨ n j = 0 := by
    intro i j hi hj hij h0
    by_contra hcon
    push Not at hcon
    have := hsub _ (pair_le hε hn hij hi hj (Nat.pos_of_ne_zero hcon.1) (Nat.pos_of_ne_zero hcon.2))
      (by simpa using h0)
    simp at this
  have htriple : ∀ i j k, i < 6 → j < 6 → k < 6 → i ≠ j → i ≠ k → j ≠ k →
      ε ^ i + (ε ^ j + ε ^ k) = 0 → n i = 0 ∨ n j = 0 ∨ n k = 0 := by
    intro i j k hi hj hk hij hik hjk h0
    by_contra hcon
    push Not at hcon
    have := hsub _ (triple_le hε hn hij hik hjk hi hj hk (Nat.pos_of_ne_zero hcon.1)
      (Nat.pos_of_ne_zero hcon.2.1) (Nat.pos_of_ne_zero hcon.2.2)) (by simpa using h0)
    simp at this
  have e3 : ε ^ 3 = -1 := by linear_combination (ε + 1) * hq
  have e4 : ε ^ 4 = -ε := by linear_combination (ε ^ 2 + ε) * hq
  have e5 : ε ^ 5 = 1 - ε := by linear_combination (ε ^ 3 + ε ^ 2 - 1) * hq
  have p03 := hpair 0 3 (by norm_num) (by norm_num) (by norm_num) (by rw [e3]; ring)
  have p14 := hpair 1 4 (by norm_num) (by norm_num) (by norm_num) (by rw [e4]; ring)
  have p25 := hpair 2 5 (by norm_num) (by norm_num) (by norm_num) (by rw [hq, e5]; ring)
  have t024 := htriple 0 2 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by rw [hq, e4]; ring)
  have t135 := htriple 1 3 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by rw [e3, e5]; ring)
  have hn1 : 2 ≤ Multiset.card M → 0 < n 1 := by omega
  refine ⟨by omega, fun h2 => ?_⟩
  simpa using mem_counts hn (hn1 h2) (by norm_num)

/-- **Sum `2`.** A multiset of at most four sixth roots of unity with sum `2` contains `1`, unless it
is `{ε, ε, ε⁵, ε⁵}`. -/
lemma sum_two (hε : IsPrimitiveRoot ε 6) {M : Multiset ℂ} (hM : ∀ z ∈ M, z ^ 6 = 1)
    (hsum : M.sum = 2) (hcard : Multiset.card M ≤ 4) :
    1 ∈ M ∨ (Multiset.card M = 4 ∧ ({ε, ε ^ 5} : Multiset ℂ) ≤ M) := by
  obtain ⟨n, hn⟩ := exists_counts hε hM
  have hc := card_counts hn
  obtain ⟨hx, hy⟩ := counts_of_sum hε hn (x := 2) (y := 0) (by rw [hsum]; simp)
  by_cases h0 : 0 < n 0
  · left
    simpa using mem_counts hn h0 (by norm_num)
  · right
    refine ⟨by omega, ?_⟩
    simpa using pair_le hε hn (i := 1) (j := 5) (by norm_num) (by norm_num) (by norm_num)
      (by omega) (by omega)

/-- **Sum `1 + ε`.** Every representation contains `1` or `ε`; one with two terms is `{1, ε}`; one
with three terms not containing `1` is `{ε, ε, ε⁵}`. -/
lemma sum_one_add (hε : IsPrimitiveRoot ε 6) {M : Multiset ℂ} (hM : ∀ z ∈ M, z ^ 6 = 1)
    (hsum : M.sum = 1 + ε) :
    (1 ∈ M ∨ ε ∈ M) ∧ (Multiset.card M = 2 → 1 ∈ M ∧ ε ∈ M) ∧
      (Multiset.card M = 3 → 1 ∉ M → ({ε, ε ^ 5} : Multiset ℂ) ≤ M) := by
  obtain ⟨n, hn⟩ := exists_counts hε hM
  have hc := card_counts hn
  obtain ⟨hx, hy⟩ := counts_of_sum hε hn (x := 1) (y := 1) (by rw [hsum]; simp)
  have m0 : 0 < n 0 → (1 : ℂ) ∈ M := fun h => by simpa using mem_counts hn h (by norm_num)
  have m1 : 0 < n 1 → ε ∈ M := fun h => by simpa using mem_counts hn h (by norm_num)
  have m0' : (1 : ℂ) ∉ M → n 0 = 0 := fun h => by
    by_contra h'; exact h (m0 (Nat.pos_of_ne_zero h'))
  refine ⟨?_, fun h2 => ⟨m0 (by omega), m1 (by omega)⟩, fun h3 h1 => ?_⟩
  · by_cases h : 0 < n 0
    · exact Or.inl (m0 h)
    · exact Or.inr (m1 (by omega))
  · have := m0' h1
    simpa using pair_le hε hn (i := 1) (j := 5) (by norm_num) (by norm_num) (by norm_num)
      (by omega) (by omega)

end PolygonLines
