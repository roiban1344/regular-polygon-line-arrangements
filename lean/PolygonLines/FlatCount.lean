import PolygonLines.FlatParam

/-!
# The number of points of a point or a segment

On a parametrized flat, the residual of a simplex row at the point of the parameters `κ` is
`q γ_s + Σ κᵢ e_{s,i}` with `q = n / rd` (`resid_plist`). For a point (`k = 0`) the number of points is
`[rd ∣ n]` (`E_point`); for a segment (`k = 1`) with the interval `(q A, q B)` of the parameter it is
`[rd ∣ n] (⌈q B⌉ - ⌊q A⌋ - 1)` (`E_seg`).
-/

namespace PolygonLines.FL

open Finset

/-- The open simplex from the residuals of the simplex rows. -/
lemma simplex_lam {d : ℕ} (hd : 0 < d) {n : ℕ} {p : Fin d → ℤ}
    (h : ∀ s ∈ simplexRows d, 0 < dot s (pn p n)) : p ∈ S3.Lam d n := by
  have h0 := h _ (by simp [simplexRows]; exact Or.inl ⟨0, hd, rfl⟩)
  rw [dot_first p n hd, pn_getD_lt p n hd] at h0
  have hstep : ∀ i (hi : i + 1 < d), p ⟨i, by omega⟩ < p ⟨i + 1, hi⟩ := by
    intro i hi
    have := h _ (by simp [simplexRows]; exact Or.inl ⟨i + 1, hi, rfl⟩)
    rw [dot_two p n (i + 1) (by omega) (by omega), pn_getD_lt p n hi, pn_getD_lt p n (by omega)] at this
    simpa using this
  have hlast := h ((List.range (d + 1)).map (fun k => if k = d then 1 else if k + 1 = d then -1 else 0))
    (List.mem_append_right _ (List.mem_singleton_self _))
  rw [dot_two p n d hd le_rfl, pn_getD_d, pn_getD_lt p n (show d - 1 < d by omega)] at hlast
  have hmono : StrictMono p := by
    obtain ⟨d', rfl⟩ : ∃ d', d = d' + 1 := ⟨d - 1, by omega⟩
    rw [Fin.strictMono_iff_lt_succ]
    intro i; exact hstep i (by omega)
  simp only [S3.Lam, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_Ioo]
  refine ⟨fun k => ⟨?_, ?_⟩, hmono⟩
  · rcases Nat.eq_zero_or_pos k with hk | hk
    · have : k = ⟨0, hd⟩ := Fin.ext hk
      rw [this]; exact h0
    · exact lt_of_lt_of_le h0 (hmono.monotone (show (⟨0, hd⟩ : Fin d) ≤ k by simp [Fin.le_def]))
  · have := hmono.monotone (show k ≤ ⟨d - 1, by omega⟩ by simp [Fin.le_def]; omega)
    linarith

/-- `γ_s = s · rn + s_d rd`. -/
def gam (d : ℕ) (rn : List ℤ) (rd : ℕ) (s : List ℤ) : ℤ := dot (s.take d) rn + s.getD d 0 * rd

/-- `e_s = s · w`. -/
def eco (d : ℕ) (w s : List ℤ) : ℤ := dot (s.take d) w

section counts

variable {d : ℕ} {R : List (List ℤ)} {rn : List ℤ} {rd : ℕ} {dirs duals : List (List ℤ)} {L : ℤ}
  {M : List (List ℤ)} {bez : List ℤ} {bez0 : ℤ}

lemma ofFn_vecOf {d : ℕ} {l : List ℤ} (hl : l.length = d) : List.ofFn (vecOf d l) = l := by
  apply List.ext_getElem (by simp [hl]); intro i h1 h2
  simp [vecOf, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h2]

/-- **The residual of a row at the point of the parameters.** -/
theorem resid_plist (H : ParamOK d R rn rd dirs duals L M bez bez0) {n : ℕ} (hd : (rd : ℤ) ∣ n)
    (κ : List ℤ) {s : List ℤ} (hs : s.length = d + 1) :
    dot s (pn (vecOf d (plist d rn rd n dirs κ)) n) =
      (n : ℤ) / rd * gam d rn rd s + dot (combo d κ dirs) (s.take d) := by
  rw [row_resid hs, ofFn_vecOf (plist_length H n κ)]
  have hst : (s.take d).length = d := by simp [hs]
  rw [plist, dot_addV_right _ _ _ (by rw [smulV, List.length_map, H.rnl, hst])
    (by rw [length_combo d H.dirl, hst]), dot_smulV_right, dot_comm (s.take d) (combo d κ dirs)]
  obtain ⟨q, hq⟩ := hd
  have hrd : (rd : ℤ) ≠ 0 := by exact_mod_cast H.rd0
  rw [hq, Int.mul_ediv_cancel_left _ hrd, gam]
  ring

/-- **A point.** -/
theorem E_point (H : ParamOK d R rn rd [] [] L M bez bez0) (hd0 : 0 < d)
    (hγ : ∀ s ∈ simplexRows d, 0 < gam d rn rd s) {n : ℕ} (hn : 0 < n) :
    E d R n = if (rd : ℤ) ∣ n then 1 else 0 := by
  rw [card_eq_of H {[]} (fun hd κ => ?_)]
  · simp
  · constructor
    · intro hκ
      rw [Finset.mem_singleton] at hκ
      subst hκ
      refine ⟨rfl, simplex_lam hd0 (fun s hs => ?_)⟩
      rw [resid_plist H hd [] (wf_simplexRows d s hs)]
      simp only [combo, dot_zeroV, add_zero]
      obtain ⟨q, hq⟩ := hd
      have hrd : (0 : ℤ) < rd := by exact_mod_cast Nat.pos_of_ne_zero H.rd0
      have hq0 : 0 < q := by
        have : (0 : ℤ) < n := by exact_mod_cast hn
        rw [hq] at this; exact pos_of_mul_pos_right this hrd.le
      rw [hq, Int.mul_ediv_cancel_left _ hrd.ne']
      exact mul_pos hq0 (hγ s hs)
    · rintro ⟨hl, -⟩
      rw [Finset.mem_singleton]
      exact List.length_eq_zero_iff.mp hl

/-- The checks of a segment: the parameter interval is `(q A, q B)` with `A = An / Ad`, `B = Bn / Bd`. -/
def checkSeg (d : ℕ) (rn : List ℤ) (rd : ℕ) (w : List ℤ) (An Ad Bn Bd : ℤ) : Bool :=
  decide (0 < Ad) && decide (0 < Bd) &&
  (simplexRows d).all (fun s =>
    let g := gam d rn rd s
    let e := eco d w s
    if 0 < e then decide (-g * Ad ≤ An * e) else if e < 0 then decide (Bn * (-e) ≤ g * Bd)
    else decide (0 < g)) &&
  (simplexRows d).any (fun s => decide (0 < eco d w s) && decide (-gam d rn rd s * Ad = An * eco d w s)) &&
  (simplexRows d).any (fun s => decide (eco d w s < 0) && decide (Bn * (-eco d w s) = gam d rn rd s * Bd))

/-- The parameter interval of a segment. -/
lemma seg_iff {w : List ℤ} {An Ad Bn Bd : ℤ} (h : checkSeg d rn rd w An Ad Bn Bd = true) {q x : ℤ}
    (hq : 0 < q) :
    (∀ s ∈ simplexRows d, 0 < q * gam d rn rd s + x * eco d w s) ↔ (q * An < x * Ad ∧ x * Bd < q * Bn) := by
  simp only [checkSeg, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.any_eq_true] at h
  obtain ⟨⟨⟨⟨hAd, hBd⟩, hall⟩, ⟨sA, hsA, hA1, hA2⟩⟩, ⟨sB, hsB, hB1, hB2⟩⟩ := h
  constructor
  · intro hx
    have a1 := hx sA hsA
    have a2 := hx sB hsB
    constructor
    · nlinarith
    · nlinarith
  · rintro ⟨hx1, hx2⟩ s hs
    have := hall s hs
    split_ifs at this with he1 he2
    · simp only [decide_eq_true_eq] at this
      nlinarith
    · simp only [decide_eq_true_eq] at this
      nlinarith
    · simp only [decide_eq_true_eq] at this
      have : eco d w s = 0 := by omega
      rw [this]; nlinarith

lemma dot_combo_one {x : ℤ} {w t : List ℤ} (hw : w.length = d) (ht : t.length = d) :
    dot (combo d [x] [w]) t = x * dot w t := by
  rw [dot_combo d t ht [w] (by simpa using hw) [x]]
  simp

lemma ediv_lt_iff' {a b x : ℤ} (hb : 0 < b) : a / b < x ↔ a < x * b := Int.ediv_lt_iff_lt_mul hb

lemma lt_neg_ediv_iff {a b x : ℤ} (hb : 0 < b) : x < -((-a) / b) ↔ x * b < a := by
  rw [lt_neg, Int.ediv_lt_iff_lt_mul hb]; constructor <;> intro h <;> linarith

/-- **A segment.** -/
theorem E_seg {w a : List ℤ} (H : ParamOK d R rn rd [w] [a] L M bez bez0) (hd0 : 0 < d)
    {An Ad Bn Bd : ℤ} (hs : checkSeg d rn rd w An Ad Bn Bd = true) {n : ℕ} (hn : 0 < n) :
    E d R n = if (rd : ℤ) ∣ n then
      ((-((-((n : ℤ) / rd * Bn)) / Bd)) - ((n : ℤ) / rd * An) / Ad - 1).toNat else 0 := by
  have hAd : 0 < Ad := by simp [checkSeg] at hs; exact hs.1.1.1.1
  have hBd : 0 < Bd := by simp [checkSeg] at hs; exact hs.1.1.1.2
  set q := (n : ℤ) / rd with hq
  rw [card_eq_of H ((Finset.Ioo (q * An / Ad) (-((-(q * Bn)) / Bd))).image (fun x => [x])) (fun hd κ => ?_)]
  · split_ifs
    · rw [Finset.card_image_of_injective _ (fun x y h => by simpa using h), Int.card_Ioo]
    · rfl
  · have hw : w.length = d := H.dirl w (by simp)
    have hrd : (0 : ℤ) < rd := by exact_mod_cast Nat.pos_of_ne_zero H.rd0
    have hq0 : 0 < q := by
      obtain ⟨c, hc⟩ := hd
      have : (0 : ℤ) < n := by exact_mod_cast hn
      rw [hq, hc, Int.mul_ediv_cancel_left _ hrd.ne']
      rw [hc] at this; exact pos_of_mul_pos_right this hrd.le
    have key : ∀ x : ℤ, vecOf d (plist d rn rd n [w] [x]) ∈ S3.Lam d n ↔
        (q * An < x * Ad ∧ x * Bd < q * Bn) := by
      intro x
      rw [← seg_iff hs hq0]
      constructor
      · intro hl s hs'
        have := lam_simplex hd0 hl s hs'
        rw [resid_plist H hd [x] (wf_simplexRows d s hs'),
          dot_combo_one hw (by simp [wf_simplexRows d s hs']), ← hq, dot_comm] at this
        exact this
      · intro hall
        apply simplex_lam hd0
        intro s hs'
        rw [resid_plist H hd [x] (wf_simplexRows d s hs'),
          dot_combo_one hw (by simp [wf_simplexRows d s hs']), ← hq, dot_comm]
        exact hall s hs'
    simp only [Finset.mem_image, Finset.mem_Ioo]
    constructor
    · rintro ⟨x, ⟨h1, h2⟩, rfl⟩
      refine ⟨rfl, (key x).mpr ⟨?_, ?_⟩⟩
      · exact (ediv_lt_iff' hAd).mp h1
      · exact (lt_neg_ediv_iff hBd).mp h2
    · rintro ⟨hl, hlam⟩
      obtain ⟨x, rfl⟩ : ∃ x, κ = [x] := by
        match κ, hl with
        | [x], _ => exact ⟨x, rfl⟩
      obtain ⟨h1, h2⟩ := (key x).mp hlam
      exact ⟨x, ⟨(ediv_lt_iff' hAd).mpr h1, (lt_neg_ediv_iff hBd).mpr h2⟩, rfl⟩

end counts

end PolygonLines.FL
