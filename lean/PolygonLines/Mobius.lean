import PolygonLines.Flat

/-!
# Counting a union of flats with Möbius coefficients

Let `W 0, …, W (m-1)` be flats, ordered by inclusion on the open simplex at all scales (`le`, exact:
`hle`), closed under intersection (`hcl`), with coefficients `c` such that `Σ_{le i j} c j = 1` for
every `i` (`hmob`), and let `Q 0, …, Q (k-1)` be further flats (isolated points) disjoint from the
`W i` and from each other. If the union `U` is the union of all of them (`hU`), then at every point of
the open simplex `[p ∈ U] = Σ c_i [p ∈ W i] + Σ [p ∈ Q j]` (`mobius_point`), and the numbers of points
add up the same way (`mobius_card`).
-/

namespace PolygonLines.FL

open Finset

/-- Inclusion of flats on the open simplex, at all scales. -/
def Incl (d : ℕ) (A B : List (List ℤ)) : Prop :=
  ∀ (n : ℕ) (p : Fin d → ℤ), p ∈ S3.Lam d n → OnFlat A n p → OnFlat B n p

/-- The hypotheses. -/
structure MobiusData (d : ℕ) (W : ℕ → List (List ℤ)) (m : ℕ) (le : ℕ → ℕ → Bool) (c : ℕ → ℤ)
    (Q : ℕ → List (List ℤ)) (k : ℕ) (inU : ℕ → (Fin d → ℤ) → Prop) : Prop where
  hle : ∀ i < m, ∀ j < m, (le i j = true ↔ Incl d (W i) (W j))
  hcl : ∀ i < m, ∀ j < m, ∀ (n : ℕ) (p : Fin d → ℤ), p ∈ S3.Lam d n → OnFlat (W i) n p →
    OnFlat (W j) n p → ∃ l < m, OnFlat (W l) n p ∧ le l i = true ∧ le l j = true
  hmob : ∀ i < m, ∑ j ∈ range m, (if le i j = true then c j else 0) = 1
  hQW : ∀ (n : ℕ) (p : Fin d → ℤ), p ∈ S3.Lam d n → ∀ i < m, OnFlat (W i) n p →
    ∀ q < k, ¬ OnFlat (Q q) n p
  hQQ : ∀ (n : ℕ) (p : Fin d → ℤ), p ∈ S3.Lam d n → ∀ q < k, ∀ q' < k, q ≠ q' →
    OnFlat (Q q) n p → ¬ OnFlat (Q q') n p
  hU : ∀ (n : ℕ) (p : Fin d → ℤ), p ∈ S3.Lam d n →
    (inU n p ↔ (∃ i < m, OnFlat (W i) n p) ∨ (∃ q < k, OnFlat (Q q) n p))

variable {d : ℕ} {W : ℕ → List (List ℤ)} {m : ℕ} {le : ℕ → ℕ → Bool} {c : ℕ → ℤ}
  {Q : ℕ → List (List ℤ)} {k : ℕ} {inU : ℕ → (Fin d → ℤ) → Prop}

lemma incl_trans {A B C : List (List ℤ)} (h1 : Incl d A B) (h2 : Incl d B C) : Incl d A C :=
  fun n p hp ha => h2 n p hp (h1 n p hp ha)

/-- At a point of some `W i`, the indices `j` with `p ∈ W j` are the `j` above one `M`. -/
lemma exists_min (H : MobiusData d W m le c Q k inU) {n : ℕ} {p : Fin d → ℤ} (hp : p ∈ S3.Lam d n)
    (hex : ∃ i < m, OnFlat (W i) n p) :
    ∃ M < m, ∀ j < m, (OnFlat (W j) n p ↔ le M j = true) := by
  classical
  set S := (range m).filter (fun i => OnFlat (W i) n p) with hS
  have hne : S.Nonempty := by
    obtain ⟨i, hi, hw⟩ := hex
    exact ⟨i, by simp [hS, hi, hw]⟩
  set sup := fun i => ((range m).filter (fun j => le i j = true)).card
  obtain ⟨M, hM, hmax⟩ := S.exists_max_image sup hne
  simp only [hS, mem_filter, mem_range] at hM
  refine ⟨M, hM.1, fun j hj => ⟨fun hw => ?_, fun hle => ?_⟩⟩
  · by_contra hc
    obtain ⟨l, hl, hwl, hlM, hlj⟩ := H.hcl M hM.1 j hj n p hp hM.2 hw
    have hsub : (range m).filter (fun j' => le M j' = true) ⊂ (range m).filter (fun j' => le l j' = true) := by
      rw [Finset.ssubset_iff_of_subset]
      · refine ⟨j, by simp [hj, hlj], by simp [hc]⟩
      · intro j' hj'
        simp only [mem_filter, mem_range] at hj' ⊢
        refine ⟨hj'.1, (H.hle l hl j' hj'.1).mpr ?_⟩
        exact incl_trans ((H.hle l hl M hM.1).mp hlM) ((H.hle M hM.1 j' hj'.1).mp hj'.2)
    have := hmax l (by simp [hS, hl, hwl])
    exact absurd (Finset.card_lt_card hsub) (not_lt.mpr this)
  · exact (H.hle M hM.1 j hj).mp hle n p hp hM.2

/-- **The pointwise identity.** -/
theorem mobius_point (H : MobiusData d W m le c Q k inU) {n : ℕ} {p : Fin d → ℤ}
    (hp : p ∈ S3.Lam d n) [Decidable (inU n p)] [∀ i, Decidable (OnFlat (W i) n p)]
    [∀ q, Decidable (OnFlat (Q q) n p)] :
    (if inU n p then (1 : ℤ) else 0) =
      ∑ i ∈ range m, (if OnFlat (W i) n p then c i else 0) +
        ∑ q ∈ range k, (if OnFlat (Q q) n p then (1 : ℤ) else 0) := by
  by_cases hW : ∃ i < m, OnFlat (W i) n p
  · obtain ⟨M, hM, hiff⟩ := exists_min H hp hW
    have h1 : ∑ i ∈ range m, (if OnFlat (W i) n p then c i else 0) = 1 := by
      rw [← H.hmob M hM]
      apply Finset.sum_congr rfl
      intro j hj
      rw [if_congr (hiff j (mem_range.mp hj)) rfl rfl]
    have h2 : ∑ q ∈ range k, (if OnFlat (Q q) n p then (1 : ℤ) else 0) = 0 := by
      apply Finset.sum_eq_zero
      intro q hq
      obtain ⟨i, hi, hw⟩ := hW
      rw [if_neg (H.hQW n p hp i hi hw q (mem_range.mp hq))]
    rw [h1, h2, if_pos ((H.hU n p hp).mpr (Or.inl hW))]; ring
  · have h1 : ∑ i ∈ range m, (if OnFlat (W i) n p then c i else 0) = 0 := by
      apply Finset.sum_eq_zero
      intro i hi
      rw [if_neg (fun hw => hW ⟨i, mem_range.mp hi, hw⟩)]
    rw [h1, zero_add]
    by_cases hQ : ∃ q < k, OnFlat (Q q) n p
    · obtain ⟨q, hq, hwq⟩ := hQ
      rw [if_pos ((H.hU n p hp).mpr (Or.inr ⟨q, hq, hwq⟩)), Finset.sum_eq_single q]
      · rw [if_pos hwq]
      · intro q' hq' hne
        rw [if_neg (H.hQQ n p hp q hq q' (mem_range.mp hq') (Ne.symm hne) hwq)]
      · intro h; exact absurd (mem_range.mpr hq) h
    · rw [if_neg (fun h => by
        rcases (H.hU n p hp).mp h with h' | h'
        · exact hW h'
        · exact hQ h')]
      symm
      apply Finset.sum_eq_zero
      intro q hq
      rw [if_neg (fun hw => hQ ⟨q, mem_range.mp hq, hw⟩)]

/-- **Counting with the Möbius coefficients.** For any condition `R` (e.g. not parallel). -/
theorem mobius_card (H : MobiusData d W m le c Q k inU) (n : ℕ) (R : (Fin d → ℤ) → Prop)
    [DecidablePred R] [DecidablePred (inU n)] [∀ i, DecidablePred (OnFlat (d := d) (W i) n)]
    [∀ q, DecidablePred (OnFlat (d := d) (Q q) n)] :
    (((S3.Lam d n).filter (fun p => inU n p ∧ R p)).card : ℤ) =
      ∑ i ∈ range m, c i * ((S3.Lam d n).filter (fun p => OnFlat (W i) n p ∧ R p)).card +
        ∑ q ∈ range k, (((S3.Lam d n).filter (fun p => OnFlat (Q q) n p ∧ R p)).card : ℤ) := by
  have e1 : (((S3.Lam d n).filter (fun p => inU n p ∧ R p)).card : ℤ) =
      ∑ p ∈ (S3.Lam d n).filter R, (if inU n p then (1 : ℤ) else 0) := by
    rw [Finset.sum_boole, Finset.filter_filter]
    congr 2; ext p; simp [and_comm]
  rw [e1, Finset.sum_congr rfl (fun p hp => mobius_point H (mem_filter.mp hp).1), Finset.sum_add_distrib,
    Finset.sum_comm, Finset.sum_comm (s := (S3.Lam d n).filter R)]
  congr 1
  · apply Finset.sum_congr rfl; intro i _
    rw [← Finset.sum_filter, Finset.sum_const, Finset.filter_filter, nsmul_eq_mul, mul_comm]
    congr 3; ext p; simp [and_comm]
  · apply Finset.sum_congr rfl; intro q _
    rw [Finset.sum_boole, Finset.filter_filter]
    congr 2; ext p; simp [and_comm]

end PolygonLines.FL
