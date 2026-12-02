import PolygonLines.CountJ
import PolygonLines.Step
import PolygonLines.Cover
import PolygonLines.Union3

/-!
# The chain of steps

`TTd V n j d p`: for `t = 2, …, j - 1`, the positions `ψ_t p` of the triple `0, 1, t` lie on a flat of `V`.
It splits into the condition for the first `j - 1` lines (`δ p`) and the triple `0, 1, j - 1`
(`TTd_step`). The hyperplane `H` of parallel outer lines and the open simplex are compatible with
`δ` and `ψ_t`.
-/

namespace PolygonLines.FL

open PolygonLines S3

/-- The condition on the triples `0, 1, t` with the flats `V`. -/
def TTd (V : List (List (List ℤ))) (n j d : ℕ) (p : Fin d → ℤ) : Prop :=
  ∀ t, 2 ≤ t → t < j → ∃ F ∈ V, OnFlat F n (selT 5 (sigPt j t) p)

lemma selT_selT {d m k : ℕ} {σ τ : ℕ → ℕ} (hσ : ∀ i < m, σ i < k) (p : Fin d → ℤ) :
    selT m σ (selT k τ p) = selT m (fun i => τ (σ i)) p := by
  funext i
  simp only [selT, dif_pos (hσ i i.isLt)]

lemma selT_congr {d m : ℕ} {σ τ : ℕ → ℕ} (h : ∀ i < m, σ i = τ i) (p : Fin d → ℤ) :
    selT m σ p = selT m τ p := by
  funext i
  simp only [selT, h i i.isLt]

lemma sigD_sigPt {j t : ℕ} (hj : 4 ≤ j) (ht2 : 2 ≤ t) (htj : t < j - 1) :
    ∀ i < 5, sigD j (sigPt (j - 1) t i) = sigPt j t i := by
  intro i hi
  interval_cases i <;> simp [sigD, sigPt] <;> (try split_ifs) <;> omega

lemma sigPt_last {j : ℕ} (hj : 4 ≤ j) : ∀ i < 5, sigPt j (j - 1) i = sigP j i := by
  intro i hi
  interval_cases i <;> simp [sigPt, sigP] <;> omega

lemma sigPt_two_four : ∀ i < 5, sigPt 4 2 i = sigD 4 i := by
  intro i hi; interval_cases i <;> simp [sigPt, sigD]

lemma sigPt_lt' {j t d : ℕ} (hj : 3 ≤ j) (htj : t < j) (hd : d = 2 * j - 1) : ∀ i < 5, sigPt j t i < d := by
  subst hd; exact sigPt_lt hj htj

/-- **The condition splits.** -/
theorem TTd_step {V : List (List (List ℤ))} {n j d : ℕ} (hj : 4 ≤ j) (hd : d = 2 * j - 1) (p : Fin d → ℤ) :
    TTd V n j d p ↔ TTd V n (j - 1) (d - 2) (selT (d - 2) (sigD j) p) ∧
      ∃ F ∈ V, OnFlat F n (selT 5 (sigPt j (j - 1)) p) := by
  unfold TTd
  have e : ∀ t, 2 ≤ t → t < j - 1 →
      selT 5 (sigPt (j - 1) t) (selT (d - 2) (sigD j) p) = selT 5 (sigPt j t) p := by
    intro t ht2 htj
    rw [selT_selT (sigPt_lt' (j := j - 1) (by omega) (by omega) (by omega))]
    exact selT_congr (sigD_sigPt hj ht2 htj) p
  constructor
  · intro h
    refine ⟨fun t ht2 htj => ?_, h (j - 1) (by omega) (by omega)⟩
    rw [e t ht2 htj]; exact h t ht2 (by omega)
  · rintro ⟨h1, h2⟩ t ht2 htj
    rcases Nat.lt_or_ge t (j - 1) with h | h
    · rw [← e t ht2 h]; exact h1 t ht2 h
    · rw [show t = j - 1 by omega]; exact h2

lemma lam_sigD {n j d : ℕ} (hj : 3 ≤ j) (hd : d = 2 * j - 1) {p : Fin d → ℤ} (hp : p ∈ Lam d n) :
    selT (d - 2) (sigD j) p ∈ Lam (d - 2) n := by
  subst hd
  exact selT_lam (by rw [show 2 * j - 1 - 2 = 2 * j - 3 by omega]; exact sigD_lt hj)
    (fun i k h hk => sigD_mono i k h (by omega)) hp

lemma sigPt_mono {j t : ℕ} (ht2 : 2 ≤ t) (htj : t < j) : ∀ i k, i < k → k < 5 → sigPt j t i < sigPt j t k := by
  intro i k h hk; interval_cases k <;> interval_cases i <;> simp [sigPt] <;> omega

lemma lam_sigPt {n j d t : ℕ} (hj : 3 ≤ j) (hd : d = 2 * j - 1) (ht2 : 2 ≤ t) (htj : t < j) {p : Fin d → ℤ}
    (hp : p ∈ Lam d n) : selT 5 (sigPt j t) p ∈ Lam 5 n :=
  selT_lam (sigPt_lt' hj htj hd) (sigPt_mono ht2 htj) hp

lemma selT_apply {d m : ℕ} {σ : ℕ → ℕ} (p : Fin d → ℤ) {i : ℕ} (hi : i < m) {k : ℕ} (hk : σ i = k)
    (hkd : k < d) : selT m σ p ⟨i, hi⟩ = p ⟨k, hkd⟩ := by
  subst hk; simp [selT, hkd]

/-- The residual of the row of `H`. -/
lemma dot_hRow {d : ℕ} (hd : 3 ≤ d) (p : Fin d → ℤ) (n : ℕ) :
    dot (hRow d) (pn p n) = p ⟨0, by omega⟩ + p ⟨d - 2, by omega⟩ - p ⟨d - 1, by omega⟩ := by
  unfold hRow
  rw [dot_map_range]
  have e : ∀ k : Fin d, (if (k : ℕ) = 0 then (1 : ℤ) else if (k : ℕ) = d - 2 then 1 else
      if (k : ℕ) = d - 1 then -1 else 0) * p k =
      (if k = ⟨0, by omega⟩ then p k else 0) + (if k = ⟨d - 2, by omega⟩ then p k else 0) -
        (if k = ⟨d - 1, by omega⟩ then p k else 0) := by
    intro k
    rcases (show (k : ℕ) = 0 ∨ (k : ℕ) = d - 2 ∨ (k : ℕ) = d - 1 ∨
        ((k : ℕ) ≠ 0 ∧ (k : ℕ) ≠ d - 2 ∧ (k : ℕ) ≠ d - 1) by omega) with h | h | h | ⟨h1, h2, h3⟩
    · simp [Fin.ext_iff, h, show (0 : ℕ) ≠ d - 2 by omega, show (0 : ℕ) ≠ d - 1 by omega]
    · simp [Fin.ext_iff, h, show d - 2 ≠ 0 by omega, show d - 2 ≠ d - 1 by omega]
    · simp [Fin.ext_iff, h, show d - 1 ≠ 0 by omega, show d - 1 ≠ d - 2 by omega]
    · simp [Fin.ext_iff, h1, h2, h3]
  rw [Finset.sum_congr rfl (fun k _ => e k), Finset.sum_sub_distrib, Finset.sum_add_distrib,
    Finset.sum_ite_eq', Finset.sum_ite_eq', Finset.sum_ite_eq']
  simp [show d ≠ 0 by omega, show d ≠ d - 2 by omega, show d ≠ d - 1 by omega]

lemma onH_iff {d : ℕ} (hd : 3 ≤ d) (p : Fin d → ℤ) (n : ℕ) :
    OnFlat [hRow d] n p ↔ p ⟨0, by omega⟩ + p ⟨d - 2, by omega⟩ = p ⟨d - 1, by omega⟩ := by
  unfold OnFlat
  simp only [List.mem_singleton, forall_eq, dot_hRow hd]
  omega

lemma onH_sigD {n j d : ℕ} (hj : 4 ≤ j) (hd : d = 2 * j - 1) (p : Fin d → ℤ) :
    OnFlat [hRow (d - 2)] n (selT (d - 2) (sigD j) p) ↔ OnFlat [hRow d] n p := by
  subst hd
  rw [onH_iff (by omega), onH_iff (by omega)]
  rw [selT_apply p _ (show sigD j 0 = 0 by simp [sigD]; omega) (by omega),
    selT_apply p _ (show sigD j (2 * j - 1 - 2 - 2) = 2 * j - 1 - 2 by simp [sigD]; split_ifs <;> omega) (by omega),
    selT_apply p _ (show sigD j (2 * j - 1 - 2 - 1) = 2 * j - 1 - 1 by simp [sigD]; split_ifs <;> omega) (by omega)]

lemma onHrow3_iff (q : Fin 5 → ℤ) (n : ℕ) : OnFlat [Hrow3] n q ↔ q 0 + q 3 = q 4 := by
  simp only [OnFlat, List.mem_singleton, forall_eq, Hrow3, pn, List.ofFn_succ, List.ofFn_zero]
  simp [FL.dot]
  constructor <;> intro h <;> linarith

lemma onH_sigPt {n j d t : ℕ} (hj : 3 ≤ j) (hd : d = 2 * j - 1) (ht2 : 2 ≤ t) (htj : t < j) (p : Fin d → ℤ) :
    OnFlat [Hrow3] n (selT 5 (sigPt j t) p) ↔ OnFlat [hRow d] n p := by
  subst hd
  rw [onHrow3_iff, onH_iff (by omega)]
  have e0 : selT 5 (sigPt j t) p 0 = p ⟨0, by omega⟩ := selT_apply p (i := 0) (by norm_num) (by simp [sigPt]) _
  have e3 : selT 5 (sigPt j t) p 3 = p ⟨2 * j - 1 - 2, by omega⟩ :=
    selT_apply p (i := 3) (by norm_num) (by simp [sigPt]; omega) _
  have e4 : selT 5 (sigPt j t) p 4 = p ⟨2 * j - 1 - 1, by omega⟩ :=
    selT_apply p (i := 4) (by norm_num) (by simp [sigPt]; omega) _
  rw [e0, e3, e4]

end PolygonLines.FL
