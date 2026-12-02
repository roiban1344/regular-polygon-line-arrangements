import PolygonLines.L3
import PolygonLines.Chain
import PolygonLines.SVData.Global
import PolygonLines.S4Data.Checks
import PolygonLines.S5Data.Checks
import PolygonLines.S6Data.Checks
import PolygonLines.S7Data.Checks
import PolygonLines.S8Data.Checks
import PolygonLines.U4Data.Final
import PolygonLines.U5Data.Final
import PolygonLines.U6Data.Final
import PolygonLines.U7Data.Final

/-!
# The number of concurrent nested lists of `j ≥ 4` lines

**Theorem.** For `n > 0`: `#Lset n j = unionFn U_j …` for `j = 4, …, 7` (`card_Lset4` … `card_Lset7`), and
`Lset n j = ∅` for `j ≥ 8` (`card_Lset_ge8`).
-/

namespace PolygonLines.FL

open PolygonLines S3

lemma U3H_eq : U3H = Hrow3 := rfl

/-- **The condition of a concurrent nested list, with the cover of three lines.** -/
theorem condJ_iff {n j : ℕ} (hj : 3 ≤ j) (hn : 0 < n) {p : Fin (2 * j - 1) → ℤ} (hp : p ∈ Lam (2 * j - 1) n) :
    CondJ n j p ↔ ¬ OnFlat [hRow (2 * j - 1)] n p ∧ TTd SV n j (2 * j - 1) p := by
  have key : ∀ t, 2 ≤ t → t < j → (Conc3 n (selT 5 (sigPt j t) p) ↔
      ¬ OnFlat [hRow (2 * j - 1)] n p ∧ ∃ F ∈ SV, OnFlat F n (selT 5 (sigPt j t) p)) := by
    intro t ht2 htj
    have hq := lam_sigPt hj rfl ht2 htj hp
    have hH := onH_sigPt (n := n) hj rfl ht2 htj p
    rw [conc3_iff, hH]
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨h2, (cov_iff U3_HM U3_elems U3_iso U3_lens.1 U3_lens.2 U3_C U3_Q (by decide) hn hq
        (fun h => h2 (hH.mp (by rw [U3H_eq] at h; exact h)))).mp h1⟩
    · rintro ⟨h2, h1⟩
      exact ⟨(cov_iff U3_HM U3_elems U3_iso U3_lens.1 U3_lens.2 U3_C U3_Q (by decide) hn hq
        (fun h => h2 (hH.mp (by rw [U3H_eq] at h; exact h)))).mpr h1, h2⟩
  unfold CondJ TTd
  constructor
  · intro h
    exact ⟨((key 2 le_rfl (by omega)).mp (h 2 le_rfl (by omega))).1,
      fun t ht2 htj => ((key t ht2 htj).mp (h t ht2 htj)).2⟩
  · rintro ⟨hH, h⟩ t ht2 htj
    exact (key t ht2 htj).mpr ⟨hH, h t ht2 htj⟩

/-! ### The steps -/

theorem tt4 {n : ℕ} (hn : 0 < n) {p : Fin 7 → ℤ} (hp : p ∈ Lam 7 n) (hH : ¬ OnFlat [hRow 7] n p) :
    TTd SV n 4 7 p ↔ ∃ G ∈ U4leaves, OnFlat G n p := by
  have e : TTd SV n 4 7 p ↔ (∃ A ∈ SV, OnFlat A n (selT 5 (sigD 4) p)) ∧
      ∃ F ∈ SV, OnFlat F n (selT 5 (sigP 4) p) := by
    rw [← selT_congr sigPt_two_four p, ← selT_congr (sigPt_last (j := 4) le_rfl) p]
    unfold TTd
    constructor
    · intro h; exact ⟨h 2 le_rfl (by norm_num), h 3 (by norm_num) (by norm_num)⟩
    · rintro ⟨h1, h2⟩ t ht2 htj
      interval_cases t
      · exact h1
      · exact h2
  rw [e]
  exact stepJ_iff (j := 4) le_rfl S4_len SV_global S4_aOK hn hp hH

theorem tt5 {n : ℕ} (hn : 0 < n) {p : Fin 9 → ℤ} (hp : p ∈ Lam 9 n) (hH : ¬ OnFlat [hRow 9] n p) :
    TTd SV n 5 9 p ↔ ∃ G ∈ U5leaves, OnFlat G n p := by
  have hq : selT 7 (sigD 5) p ∈ Lam 7 n := lam_sigD (j := 5) (by norm_num) rfl hp
  have hHq : ¬ OnFlat [hRow 7] n (selT 7 (sigD 5) p) := by
    rw [show (7 : ℕ) = 9 - 2 from rfl, onH_sigD (j := 5) (by norm_num) rfl]; exact hH
  calc TTd SV n 5 9 p ↔ TTd SV n 4 7 (selT 7 (sigD 5) p) ∧
        ∃ F ∈ SV, OnFlat F n (selT 5 (sigPt 5 4) p) := TTd_step (j := 5) (by norm_num) rfl p
    _ ↔ (∃ G ∈ U4leaves, OnFlat G n (selT 7 (sigD 5) p)) ∧ ∃ F ∈ SV, OnFlat F n (selT 5 (sigP 5) p) := by
        rw [tt4 hn hq hHq, selT_congr (sigPt_last (j := 5) (by norm_num)) p]
    _ ↔ (∃ A ∈ covOf U4u U4es U4is, OnFlat A n (selT 7 (sigD 5) p)) ∧
        ∃ F ∈ SV, OnFlat F n (selT 5 (sigP 5) p) := by
        exact and_congr_left' (cov_iff U4_HM U4_elems U4_iso U4_lens.1 U4_lens.2 U4_C U4_Q (by decide) hn hq hHq)
    _ ↔ ∃ G ∈ U5leaves, OnFlat G n p := stepJ_iff (j := 5) (by norm_num) S5_len SV_global S5_aOK hn hp hH

theorem tt6 {n : ℕ} (hn : 0 < n) {p : Fin 11 → ℤ} (hp : p ∈ Lam 11 n) (hH : ¬ OnFlat [hRow 11] n p) :
    TTd SV n 6 11 p ↔ ∃ G ∈ U6leaves, OnFlat G n p := by
  have hq : selT 9 (sigD 6) p ∈ Lam 9 n := lam_sigD (j := 6) (by norm_num) rfl hp
  have hHq : ¬ OnFlat [hRow 9] n (selT 9 (sigD 6) p) := by
    rw [show (9 : ℕ) = 11 - 2 from rfl, onH_sigD (j := 6) (by norm_num) rfl]; exact hH
  calc TTd SV n 6 11 p ↔ TTd SV n 5 9 (selT 9 (sigD 6) p) ∧
        ∃ F ∈ SV, OnFlat F n (selT 5 (sigPt 6 5) p) := TTd_step (j := 6) (by norm_num) rfl p
    _ ↔ (∃ G ∈ U5leaves, OnFlat G n (selT 9 (sigD 6) p)) ∧ ∃ F ∈ SV, OnFlat F n (selT 5 (sigP 6) p) := by
        rw [tt5 hn hq hHq, selT_congr (sigPt_last (j := 6) (by norm_num)) p]
    _ ↔ (∃ A ∈ covOf U5u U5es U5is, OnFlat A n (selT 9 (sigD 6) p)) ∧
        ∃ F ∈ SV, OnFlat F n (selT 5 (sigP 6) p) := by
        exact and_congr_left' (cov_iff U5_HM U5_elems U5_iso U5_lens.1 U5_lens.2 U5_C U5_Q (by decide) hn hq hHq)
    _ ↔ ∃ G ∈ U6leaves, OnFlat G n p := stepJ_iff (j := 6) (by norm_num) S6_len SV_global S6_aOK hn hp hH

theorem tt7 {n : ℕ} (hn : 0 < n) {p : Fin 13 → ℤ} (hp : p ∈ Lam 13 n) (hH : ¬ OnFlat [hRow 13] n p) :
    TTd SV n 7 13 p ↔ ∃ G ∈ U7leaves, OnFlat G n p := by
  have hq : selT 11 (sigD 7) p ∈ Lam 11 n := lam_sigD (j := 7) (by norm_num) rfl hp
  have hHq : ¬ OnFlat [hRow 11] n (selT 11 (sigD 7) p) := by
    rw [show (11 : ℕ) = 13 - 2 from rfl, onH_sigD (j := 7) (by norm_num) rfl]; exact hH
  calc TTd SV n 7 13 p ↔ TTd SV n 6 11 (selT 11 (sigD 7) p) ∧
        ∃ F ∈ SV, OnFlat F n (selT 5 (sigPt 7 6) p) := TTd_step (j := 7) (by norm_num) rfl p
    _ ↔ (∃ G ∈ U6leaves, OnFlat G n (selT 11 (sigD 7) p)) ∧ ∃ F ∈ SV, OnFlat F n (selT 5 (sigP 7) p) := by
        rw [tt6 hn hq hHq, selT_congr (sigPt_last (j := 7) (by norm_num)) p]
    _ ↔ (∃ A ∈ covOf U6u U6es U6is, OnFlat A n (selT 11 (sigD 7) p)) ∧
        ∃ F ∈ SV, OnFlat F n (selT 5 (sigP 7) p) := by
        exact and_congr_left' (cov_iff U6_HM U6_elems U6_iso U6_lens.1 U6_lens.2 U6_C U6_Q (by decide) hn hq hHq)
    _ ↔ ∃ G ∈ U7leaves, OnFlat G n p := stepJ_iff (j := 7) (by norm_num) S7_len SV_global S7_aOK hn hp hH

theorem S8_empty : stepOut 8 (covOf U7u U7es U7is) S8A SVFT = [] := by decide +kernel

theorem tt8 {n : ℕ} (hn : 0 < n) {p : Fin 15 → ℤ} (hp : p ∈ Lam 15 n) (hH : ¬ OnFlat [hRow 15] n p) :
    ¬ TTd SV n 8 15 p := by
  have hq : selT 13 (sigD 8) p ∈ Lam 13 n := lam_sigD (j := 8) (by norm_num) rfl hp
  have hHq : ¬ OnFlat [hRow 13] n (selT 13 (sigD 8) p) := by
    rw [show (13 : ℕ) = 15 - 2 from rfl, onH_sigD (j := 8) (by norm_num) rfl]; exact hH
  intro h
  rw [TTd_step (j := 8) (by norm_num) rfl p] at h
  obtain ⟨h1, h2⟩ := h
  have h1' := (tt7 hn hq hHq).mp h1
  replace h1' := (cov_iff U7_HM U7_elems U7_iso U7_lens.1 U7_lens.2 U7_C U7_Q (by decide) hn hq hHq).mp h1'
  rw [selT_congr (sigPt_last (j := 8) (by norm_num)) p] at h2
  obtain ⟨G, hG, -⟩ := (stepJ_iff (j := 8) (by norm_num) S8_len SV_global S8_aOK hn hp hH).mp ⟨h1', h2⟩
  rw [S8_empty] at hG
  simp at hG

/-- No concurrent nested list of `j ≥ 8` lines. -/
theorem tt_ge8 {n : ℕ} (hn : 0 < n) : ∀ j, 8 ≤ j → ∀ d, d = 2 * j - 1 → ∀ p : Fin d → ℤ, p ∈ Lam d n →
    ¬ OnFlat [hRow d] n p → ¬ TTd SV n j d p := by
  intro j hj
  induction j, hj using Nat.le_induction with
  | base => intro d hd p hp hH; subst hd; exact tt8 hn hp hH
  | succ j hj ih =>
    intro d hd p hp hH h
    rw [TTd_step (j := j + 1) (by omega) hd p] at h
    refine ih (d - 2) (by omega) _ (lam_sigD (j := j + 1) (by omega) hd hp) ?_ (by simpa using h.1)
    rw [onH_sigD (j := j + 1) (by omega) hd]; exact hH

/-! ### The counts -/

lemma condJ_tt {n j : ℕ} (hj : 3 ≤ j) (hn : 0 < n) {U : List (List (List ℤ))} {p : Fin (2 * j - 1) → ℤ}
    (hp : p ∈ Lam (2 * j - 1) n)
    (htt : p ∈ Lam (2 * j - 1) n → ¬ OnFlat [hRow (2 * j - 1)] n p →
      (TTd SV n j (2 * j - 1) p ↔ ∃ G ∈ U, OnFlat G n p)) :
    CondJ n j p ↔ (∃ G ∈ U, OnFlat G n p) ∧ ¬ OnFlat [hRow (2 * j - 1)] n p := by
  rw [condJ_iff hj hn hp]
  constructor
  · rintro ⟨hH, ht⟩; exact ⟨(htt hp hH).mp ht, hH⟩
  · rintro ⟨hG, hH⟩; exact ⟨hH, (htt hp hH).mpr hG⟩

theorem card_Lset4 {n : ℕ} (hn : 0 < n) : ((Lset n 4).card : ℤ) = unionFn U4u U4es U4is n := by
  rw [card_LsetJ (j := 4) (by norm_num) hn, ← card_union_eq_of (by decide) (by decide) U4_elems U4_mob
    U4_iso U4_HM U4_lens.1 U4_lens.2 U4_C U4_Q hn]
  exact_mod_cast card_filter_congr' (fun p hp => condJ_tt (by norm_num) hn hp (fun hp hH => tt4 hn hp hH))

theorem card_Lset5 {n : ℕ} (hn : 0 < n) : ((Lset n 5).card : ℤ) = unionFn U5u U5es U5is n := by
  rw [card_LsetJ (j := 5) (by norm_num) hn, ← card_union_eq_of (by decide) (by decide) U5_elems U5_mob
    U5_iso U5_HM U5_lens.1 U5_lens.2 U5_C U5_Q hn]
  exact_mod_cast card_filter_congr' (fun p hp => condJ_tt (by norm_num) hn hp (fun hp hH => tt5 hn hp hH))

theorem card_Lset6 {n : ℕ} (hn : 0 < n) : ((Lset n 6).card : ℤ) = unionFn U6u U6es U6is n := by
  rw [card_LsetJ (j := 6) (by norm_num) hn, ← card_union_eq_of (by decide) (by decide) U6_elems U6_mob
    U6_iso U6_HM U6_lens.1 U6_lens.2 U6_C U6_Q hn]
  exact_mod_cast card_filter_congr' (fun p hp => condJ_tt (by norm_num) hn hp (fun hp hH => tt6 hn hp hH))

theorem card_Lset7 {n : ℕ} (hn : 0 < n) : ((Lset n 7).card : ℤ) = unionFn U7u U7es U7is n := by
  rw [card_LsetJ (j := 7) (by norm_num) hn, ← card_union_eq_of (by decide) (by decide) U7_elems U7_mob
    U7_iso U7_HM U7_lens.1 U7_lens.2 U7_C U7_Q hn]
  exact_mod_cast card_filter_congr' (fun p hp => condJ_tt (by norm_num) hn hp (fun hp hH => tt7 hn hp hH))

/-- **No concurrent nested lists of `j ≥ 8` lines.** -/
theorem card_Lset_ge8 {n j : ℕ} (hn : 0 < n) (hj : 8 ≤ j) : (Lset n j).card = 0 := by
  classical
  rw [card_LsetJ (j := j) (by omega) hn]
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro p hp h
  rw [condJ_iff (by omega) hn hp] at h
  exact tt_ge8 hn j hj _ rfl p hp h.1 h.2

end PolygonLines.FL
