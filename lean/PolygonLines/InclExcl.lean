import PolygonLines.Count

/-!
# Counting the exterior points by inclusion–exclusion

A point met by exactly `k ≥ 2` lines contains `C(k, j)` sets of `j` concurrent lines, and
`∑_{j ≥ 2} (-1)^j (j - 1) C(k, j) = 1` (`alt_sum_choose`). So the number of intersection points
outside the circle is `X(n) = ∑_{j ≥ 2} (-1)^j (j - 1) b_j(n)` (`card_exterior`), where `b_j(n)`
counts the sets of `j` lines through a common exterior point (`bset`).
-/

namespace PolygonLines

open Finset

/-- `∑_{j=0}^{k} (-1)^j (j - 1) C(k, j) = 0` for `k ≥ 2`. -/
lemma alt_sum_choose_zero {k : ℕ} (hk : 2 ≤ k) :
    ∑ j ∈ range (k + 1), ((-1 : ℤ) ^ j * ((j : ℤ) - 1) * k.choose j) = 0 := by
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  have hA : ∑ j ∈ range (m + 1 + 1), ((-1 : ℤ) ^ j * ((m + 1).choose j : ℤ)) = 0 :=
    Int.alternating_sum_range_choose_of_ne (by omega)
  have hB : ∑ j ∈ range (m + 1 + 1), ((-1 : ℤ) ^ j * (j : ℤ) * ((m + 1).choose j : ℤ)) = 0 := by
    rw [sum_range_succ']
    simp only [Nat.cast_zero, mul_zero, zero_mul, add_zero]
    have : ∀ i ∈ range (m + 1), ((-1 : ℤ) ^ (i + 1) * ((i + 1 : ℕ) : ℤ) *
        ((m + 1).choose (i + 1) : ℤ)) = -((m + 1 : ℤ) * ((-1) ^ i * (m.choose i : ℤ))) := by
      intro i _
      have h := Nat.add_one_mul_choose_eq m i
      have h' : ((m + 1 : ℕ) : ℤ) * (m.choose i : ℤ) = ((m + 1).choose (i + 1) : ℤ) * ((i + 1 : ℕ) : ℤ) := by
        exact_mod_cast h
      push_cast at h' ⊢
      rw [pow_succ]
      linear_combination ((-1 : ℤ) ^ i) * h'
    rw [sum_congr rfl this, sum_neg_distrib, ← mul_sum, Int.alternating_sum_range_choose]
    simp only [show m ≠ 0 by omega, ↓reduceIte, mul_zero, neg_zero]
  have : ∀ j ∈ range (m + 1 + 1), ((-1 : ℤ) ^ j * ((j : ℤ) - 1) * ((m + 1).choose j : ℤ)) =
      (-1 : ℤ) ^ j * (j : ℤ) * ((m + 1).choose j : ℤ) - (-1 : ℤ) ^ j * ((m + 1).choose j : ℤ) :=
    fun j _ => by ring
  rw [sum_congr rfl this, sum_sub_distrib, hA, hB, sub_zero]

/-- `∑_{2 ≤ j ≤ N} (-1)^j (j - 1) C(k, j) = 1` for `2 ≤ k ≤ N`. -/
lemma alt_sum_choose {k N : ℕ} (hk : 2 ≤ k) (hN : k ≤ N) :
    ∑ j ∈ Ico 2 (N + 1), ((-1 : ℤ) ^ j * ((j : ℤ) - 1) * k.choose j) = 1 := by
  have h0 := alt_sum_choose_zero hk
  have hsplit : ∑ j ∈ range (N + 1), ((-1 : ℤ) ^ j * ((j : ℤ) - 1) * k.choose j) =
      ∑ j ∈ range (k + 1), ((-1 : ℤ) ^ j * ((j : ℤ) - 1) * k.choose j) := by
    refine (sum_subset (range_subset_range.mpr (by omega)) ?_).symm
    intro j _ hj
    rw [mem_range, not_lt] at hj
    rw [Nat.choose_eq_zero_of_lt (by omega)]
    simp
  rw [h0] at hsplit
  have : range (N + 1) = range 2 ∪ Ico 2 (N + 1) := by
    rw [show range 2 = Ico 0 2 from range_eq_Ico 2, Ico_union_Ico_eq_Ico (by omega) (by omega),
      range_eq_Ico]
  rw [this, sum_union (by
    rw [range_eq_Ico]; exact Ico_disjoint_Ico_consecutive 0 2 (N + 1))] at hsplit
  simp [sum_range_succ] at hsplit
  linarith

open Complex

lemma mem_pairs {n : ℕ} {p : ℕ × ℕ} : p ∈ pairs n ↔ p.1 < n ∧ p.2 < n ∧ p.1 < p.2 := by
  simp [pairs, and_assoc]

/-- Two different chords have at most one common point of their lines. -/
lemma eq_of_mem_two {n : ℕ} {p q : ℕ × ℕ} (hp : p ∈ pairs n) (hq : q ∈ pairs n) (hpq : p ≠ q)
    {z z' : ℂ} (hz1 : z ∈ L n p.1 p.2) (hz2 : z ∈ L n q.1 q.2) (hz1' : z' ∈ L n p.1 p.2)
    (hz2' : z' ∈ L n q.1 q.2) : z = z' := by
  rw [mem_pairs] at hp hq
  have v := fun a b (ha : a < n) (hb : b < n) (hab : a ≠ b) => vertex_injective ha hb hab
  have hne1 : ¬(vertex n p.1 = vertex n q.1 ∧ vertex n p.2 = vertex n q.2) := by
    rintro ⟨h1, h2⟩
    apply hpq
    have e1 : p.1 = q.1 := by_contra fun h => v _ _ hp.1 hq.1 h h1
    have e2 : p.2 = q.2 := by_contra fun h => v _ _ hp.2.1 hq.2.1 h h2
    exact Prod.ext e1 e2
  have hne2 : ¬(vertex n p.1 = vertex n q.2 ∧ vertex n p.2 = vertex n q.1) := by
    rintro ⟨h1, h2⟩
    have e1 : p.1 = q.2 := by_contra fun h => v _ _ hp.1 hq.2.1 h h1
    have e2 : p.2 = q.1 := by_contra fun h => v _ _ hp.2.1 hq.1 h h2
    omega
  have hpar := (exists_mem_inter_iff (norm_vertex (n := n) p.1) (norm_vertex p.2)
    (norm_vertex q.1) (norm_vertex q.2) (v _ _ hp.1 hp.2.1 hp.2.2.ne) (v _ _ hq.1 hq.2.1 hq.2.2.ne)
    hne1 hne2).mp ⟨z, hz1, hz2⟩
  exact eq_of_mem_inter (norm_vertex p.1) (norm_vertex p.2) (norm_vertex q.1) (norm_vertex q.2)
    (v _ _ hp.1 hp.2.1 hp.2.2.ne) (v _ _ hq.1 hq.2.1 hq.2.2.ne) hpar hz1 hz2 hz1' hz2'

/-- The chords whose lines pass through `z`. -/
noncomputable def through (n : ℕ) (z : ℂ) : Finset (ℕ × ℕ) := by
  classical
  exact (pairs n).filter (fun p => z ∈ L n p.1 p.2)

lemma mem_through {n : ℕ} {z : ℂ} {p : ℕ × ℕ} : p ∈ through n z ↔ p ∈ pairs n ∧ z ∈ L n p.1 p.2 := by
  classical
  simp [through]

/-- The exterior common point of a set of chords (`0` if there is none). -/
noncomputable def ptOf (n : ℕ) (T : Finset (ℕ × ℕ)) : ℂ := by
  classical
  exact if h : ∃ z, 1 < ‖z‖ ∧ ∀ p ∈ T, z ∈ L n p.1 p.2 then h.choose else 0

/-- The intersection points outside the circle. -/
noncomputable def Efin (n : ℕ) : Finset ℂ := by
  classical
  exact (bset n 2).image (ptOf n)

lemma ptOf_spec {n j : ℕ} {T : Finset (ℕ × ℕ)} (hT : T ∈ bset n j) :
    1 < ‖ptOf n T‖ ∧ ∀ p ∈ T, ptOf n T ∈ L n p.1 p.2 := by
  classical
  unfold bset at hT
  rw [mem_filter] at hT
  unfold ptOf
  split_ifs with h
  · exact h.choose_spec
  · exact absurd hT.2 h

lemma bset_sub {n j : ℕ} {T : Finset (ℕ × ℕ)} (hT : T ∈ bset n j) : T ⊆ pairs n ∧ T.card = j := by
  classical
  unfold bset at hT
  rw [mem_filter, mem_powersetCard] at hT
  exact hT.1

lemma mem_bset {n j : ℕ} {T : Finset (ℕ × ℕ)} :
    T ∈ bset n j ↔ T ⊆ pairs n ∧ T.card = j ∧ ∃ z, 1 < ‖z‖ ∧ ∀ p ∈ T, z ∈ L n p.1 p.2 := by
  classical
  unfold bset
  rw [mem_filter, mem_powersetCard, and_assoc]

lemma mem_Efin {n : ℕ} {z : ℂ} :
    z ∈ Efin n ↔ 1 < ‖z‖ ∧ 2 ≤ (through n z).card := by
  classical
  unfold Efin
  rw [mem_image]
  constructor
  · rintro ⟨T, hT, rfl⟩
    refine ⟨(ptOf_spec hT).1, ?_⟩
    rw [← (bset_sub hT).2]
    exact card_le_card (fun p hp => mem_through.mpr ⟨(bset_sub hT).1 hp, (ptOf_spec hT).2 p hp⟩)
  · rintro ⟨hz, h2⟩
    obtain ⟨T, hT, hTc⟩ := exists_subset_card_eq h2
    have hTb : T ∈ bset n 2 := mem_bset.mpr ⟨fun p hp => (mem_through.mp (hT hp)).1, hTc,
      z, hz, fun p hp => (mem_through.mp (hT hp)).2⟩
    refine ⟨T, hTb, ?_⟩
    obtain ⟨p, q, hpq, rfl⟩ := card_eq_two.mp hTc
    have hp := mem_through.mp (hT (mem_insert_self p {q}))
    have hq := mem_through.mp (hT (mem_insert_of_mem (mem_singleton_self q)))
    have s := (ptOf_spec hTb).2
    exact eq_of_mem_two hp.1 hq.1 hpq (s p (mem_insert_self p {q}))
      (s q (mem_insert_of_mem (mem_singleton_self q))) hp.2 hq.2

/-- For `j ≥ 2`, the sets of `j` lines through an exterior point, grouped by the point. -/
lemma bset_eq_biUnion {n j : ℕ} (hj : 2 ≤ j) :
    bset n j = (Efin n).biUnion (fun z => (through n z).powersetCard j) := by
  classical
  ext T
  rw [mem_biUnion]
  constructor
  · intro hT
    obtain ⟨hsub, hcard, z, hz, hzT⟩ := mem_bset.mp hT
    refine ⟨z, mem_Efin.mpr ⟨hz, ?_⟩, mem_powersetCard.mpr ⟨fun p hp =>
      mem_through.mpr ⟨hsub hp, hzT p hp⟩, hcard⟩⟩
    rw [← hcard] at hj
    exact hj.trans (card_le_card fun p hp => mem_through.mpr ⟨hsub hp, hzT p hp⟩)
  · rintro ⟨z, hz, hT⟩
    rw [mem_powersetCard] at hT
    exact mem_bset.mpr ⟨fun p hp => (mem_through.mp (hT.1 hp)).1, hT.2, z, (mem_Efin.mp hz).1,
      fun p hp => (mem_through.mp (hT.1 hp)).2⟩

lemma card_bset {n j : ℕ} (hj : 2 ≤ j) :
    (bset n j).card = ∑ z ∈ Efin n, (through n z).card.choose j := by
  classical
  rw [bset_eq_biUnion hj, card_biUnion]
  · exact sum_congr rfl (fun z _ => card_powersetCard _ _)
  · intro z _ z' _ hzz'
    rw [Function.onFun, disjoint_left]
    intro T hT hT'
    rw [mem_powersetCard] at hT hT'
    obtain ⟨p, hp, q, hq, hpq⟩ := one_lt_card.mp (by omega : 1 < T.card)
    have a := mem_through.mp (hT.1 hp)
    have b := mem_through.mp (hT.1 hq)
    have c := mem_through.mp (hT'.1 hp)
    have d := mem_through.mp (hT'.1 hq)
    exact hzz' (eq_of_mem_two a.1 b.1 hpq a.2 b.2 c.2 d.2)

/-- The intersection points outside the circle. -/
def extPoints (n : ℕ) : Set ℂ := {z | z ∈ intersectionPoints n ∧ 1 < ‖z‖}

lemma chord_mem_pairs {n : ℕ} (c : Chord n) : ((c.1.1 : ℕ), (c.1.2 : ℕ)) ∈ pairs n :=
  mem_pairs.mpr ⟨c.1.1.2, c.1.2.2, c.2⟩

lemma extPoints_eq (n : ℕ) : extPoints n = ↑(Efin n) := by
  ext z
  simp only [extPoints, intersectionPoints, Set.mem_ofPred_eq, mem_coe, mem_Efin]
  constructor
  · rintro ⟨⟨c, d, hcd, hc, hd⟩, hz⟩
    refine ⟨hz, ?_⟩
    have hc' : ((c.1.1 : ℕ), (c.1.2 : ℕ)) ∈ through n z := mem_through.mpr ⟨chord_mem_pairs c, hc⟩
    have hd' : ((d.1.1 : ℕ), (d.1.2 : ℕ)) ∈ through n z := mem_through.mpr ⟨chord_mem_pairs d, hd⟩
    have hne : ((c.1.1 : ℕ), (c.1.2 : ℕ)) ≠ ((d.1.1 : ℕ), (d.1.2 : ℕ)) := by
      intro h
      apply hcd
      simp only [Prod.mk.injEq] at h
      exact Subtype.ext (Prod.ext (Fin.ext h.1) (Fin.ext h.2))
    exact one_lt_card.mpr ⟨_, hc', _, hd', hne⟩
  · rintro ⟨hz, h2⟩
    refine ⟨?_, hz⟩
    obtain ⟨p, hp, q, hq, hpq⟩ := one_lt_card.mp (by omega : 1 < (through n z).card)
    obtain ⟨hp1, hp2⟩ := mem_through.mp hp
    obtain ⟨hq1, hq2⟩ := mem_through.mp hq
    rw [mem_pairs] at hp1 hq1
    refine ⟨⟨(⟨p.1, hp1.1⟩, ⟨p.2, hp1.2.1⟩), hp1.2.2⟩, ⟨(⟨q.1, hq1.1⟩, ⟨q.2, hq1.2.1⟩), hq1.2.2⟩,
      ?_, hp2, hq2⟩
    intro h
    apply hpq
    have := congrArg (fun c : Chord n => ((c.1.1 : ℕ), (c.1.2 : ℕ))) h
    simpa using this

/-- **Inclusion–exclusion** (Paper I, (7.1)): the number of intersection points outside the circle is
`X(n) = ∑_{j ≥ 2} (-1)^j (j - 1) b_j(n)`. -/
theorem card_extPoints (n : ℕ) :
    ((extPoints n).ncard : ℤ) = ∑ j ∈ Ico 2 ((pairs n).card + 1),
      (-1 : ℤ) ^ j * ((j : ℤ) - 1) * (bset n j).card := by
  classical
  rw [extPoints_eq, Set.ncard_coe_finset]
  have hk : ∀ z ∈ Efin n, 2 ≤ (through n z).card ∧ (through n z).card ≤ (pairs n).card :=
    fun z hz => ⟨(mem_Efin.mp hz).2, card_le_card (filter_subset _ _)⟩
  calc ((Efin n).card : ℤ) = ∑ z ∈ Efin n, (1 : ℤ) := by simp
    _ = ∑ z ∈ Efin n, ∑ j ∈ Ico 2 ((pairs n).card + 1),
          ((-1 : ℤ) ^ j * ((j : ℤ) - 1) * (through n z).card.choose j) :=
        sum_congr rfl (fun z hz => (alt_sum_choose (hk z hz).1 (hk z hz).2).symm)
    _ = ∑ j ∈ Ico 2 ((pairs n).card + 1), ∑ z ∈ Efin n,
          ((-1 : ℤ) ^ j * ((j : ℤ) - 1) * (through n z).card.choose j) := sum_comm
    _ = _ := by
        refine sum_congr rfl (fun j hj => ?_)
        rw [← mul_sum, card_bset (mem_Ico.mp hj).1]
        push_cast
        rfl

end PolygonLines
