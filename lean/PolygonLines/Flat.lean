import PolygonLines.FlatDefs
import PolygonLines.Count3

/-!
# Flats and certificates: meaning

The positions `p` at the scale `n` are the list `pn p n = [p₁, …, p_d, n]`; a row is satisfied when
its dot product with `pn p n` is `0`. The checks of `FlatDefs` imply: inclusion of flats
(`sub_sound`), emptiness at positive scales (`incons_sound`), emptiness on the open simplex
(`farkas_sound'`), and bounds on the open simplex (`bound_sound`).
-/

namespace PolygonLines.FL

open Finset

/-- The positions and the scale as a list. -/
def pn {d : ℕ} (p : Fin d → ℤ) (n : ℕ) : List ℤ := List.ofFn p ++ [(n : ℤ)]

lemma pn_length {d : ℕ} (p : Fin d → ℤ) (n : ℕ) : (pn p n).length = d + 1 := by simp [pn]

/-- `p` lies on the flat `A` at the scale `n`. -/
def OnFlat {d : ℕ} (A : List (List ℤ)) (n : ℕ) (p : Fin d → ℤ) : Prop := ∀ r ∈ A, dot r (pn p n) = 0

instance onFlat_decidable {d : ℕ} (A : List (List ℤ)) (n : ℕ) : DecidablePred (fun p : Fin d → ℤ => OnFlat A n p) :=
  fun p => by unfold OnFlat; infer_instance

lemma dot_addV : ∀ (x y z : List ℤ), x.length = z.length → y.length = z.length →
    dot (addV x y) z = dot x z + dot y z
  | [], [], [], _, _ => by simp [dot, addV]
  | a :: x, b :: y, c :: z, h1, h2 => by
    simp only [List.length_cons, Nat.add_right_cancel_iff] at h1 h2
    simp only [addV, dot, dot_addV x y z h1 h2]; ring
  | [], _ :: _, _, h1, h2 => by simp at h1 h2; omega
  | _ :: _, [], _, h1, h2 => by simp at h1 h2; omega
  | [], [], _ :: _, h1, _ => by simp at h1
  | _ :: _, _ :: _, [], h1, _ => by simp at h1

lemma length_addV : ∀ (x y : List ℤ), (addV x y).length = min x.length y.length
  | [], _ => by simp [addV]
  | _ :: _, [] => by simp [addV]
  | a :: x, b :: y => by simp [addV, length_addV x y, Nat.succ_min_succ]

lemma dot_smulV (k : ℤ) : ∀ (x z : List ℤ), dot (smulV k x) z = k * dot x z
  | [], _ => by simp [dot, smulV]
  | _ :: _, [] => by simp [dot, smulV]
  | a :: x, c :: z => by
    have := dot_smulV k x z
    simp only [smulV, List.map_cons] at this ⊢
    simp only [dot, this]; ring

lemma dot_zeroV (m : ℕ) (z : List ℤ) : dot (zeroV m) z = 0 := by
  induction m generalizing z with
  | zero => simp [zeroV, dot]
  | succ m ih =>
    cases z with
    | nil => simp [zeroV, List.replicate_succ, dot]
    | cons c z => simp only [zeroV, List.replicate_succ, dot] at ih ⊢; rw [ih]; ring

lemma length_combo {A : List (List ℤ)} (m : ℕ) (hA : ∀ r ∈ A, r.length = m) :
    ∀ (μ : List ℤ), (combo m μ A).length = m := by
  induction A with
  | nil => intro μ; cases μ <;> simp [combo, zeroV]
  | cons r A ih =>
    intro μ
    cases μ with
    | nil => simp [combo, zeroV]
    | cons a μ =>
      simp only [combo, length_addV, smulV, List.length_map]
      rw [hA r (by simp), ih (fun r' h => hA r' (by simp [h])) μ, min_self]

/-- The dot product of a combination. -/
lemma dot_combo (m : ℕ) (z : List ℤ) (hz : z.length = m) :
    ∀ (A : List (List ℤ)), (∀ r ∈ A, r.length = m) → ∀ (μ : List ℤ),
      dot (combo m μ A) z = (List.zipWith (fun a r => a * dot r z) μ A).sum
  | [], _, μ => by cases μ <;> simp [combo, dot_zeroV]
  | r :: A, hA, [] => by simp [combo, dot_zeroV]
  | r :: A, hA, a :: μ => by
    have ih := dot_combo m z hz A (fun r' h => hA r' (by simp [h])) μ
    simp only [combo, List.zipWith_cons_cons, List.sum_cons]
    rw [dot_addV _ _ _ (by simp [smulV, hA r (by simp), hz])
      (by rw [length_combo m (fun r' h => hA r' (by simp [h])), hz]), dot_smulV, ih]

lemma sum_zipWith_zero {μ : List ℤ} {A : List (List ℤ)} {z : List ℤ} (h : ∀ r ∈ A, dot r z = 0) :
    (List.zipWith (fun a r => a * dot r z) μ A).sum = 0 := by
  induction A generalizing μ with
  | nil => simp
  | cons r A ih =>
    cases μ with
    | nil => simp
    | cons a μ =>
      simp only [List.zipWith_cons_cons, List.sum_cons, h r (by simp),
        ih (fun r' hr' => h r' (by simp [hr']))]
      ring

/-- Rows of the right length. -/
def Wf (m : ℕ) (A : List (List ℤ)) : Prop := ∀ r ∈ A, r.length = m

lemma dot_combo_zero {m : ℕ} {A : List (List ℤ)} (hA : Wf m A) {z : List ℤ} (hz : z.length = m)
    (h : ∀ r ∈ A, dot r z = 0) (μ : List ℤ) : dot (combo m μ A) z = 0 := by
  rw [dot_combo m z hz A hA μ, sum_zipWith_zero h]

lemma beq_list_iff {x y : List ℤ} : (x == y) = true ↔ x = y := by simp

/-- **Inclusion.** -/
theorem comb_sound {m : ℕ} {A : List (List ℤ)} (hA : Wf m A) {b : List ℤ} {D : ℤ} {μ : List ℤ}
    (h : checkComb m A b D μ = true) {z : List ℤ} (hz : z.length = m) (hz0 : ∀ r ∈ A, dot r z = 0) :
    dot b z = 0 := by
  simp only [checkComb, Bool.and_eq_true, bne_iff_ne, ne_eq, beq_iff_eq] at h
  obtain ⟨⟨hD, -⟩, he⟩ := h
  have := congrArg (fun v => dot v z) he
  simp only [dot_smulV, dot_combo_zero hA hz hz0 μ] at this
  rcases mul_eq_zero.mp this with h0 | h0
  · exact absurd h0 hD
  · exact h0

theorem sub_sound {d : ℕ} {A B : List (List ℤ)} (hA : Wf (d + 1) A) {cert : List (ℤ × List ℤ)}
    (h : checkSub (d + 1) A B cert = true) {n : ℕ} {p : Fin d → ℤ} (hp : OnFlat A n p) : OnFlat B n p := by
  simp only [checkSub, Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at h
  obtain ⟨hl, hall⟩ := h
  intro b hb
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hb
  have hi' : i < cert.length := hl ▸ hi
  have := hall (B[i], cert[i]) (List.mem_iff_getElem.mpr ⟨i, by simp [hi, hi'], by simp⟩)
  exact comb_sound hA this (pn_length p n) hp

lemma dot_append : ∀ (x1 x2 z1 z2 : List ℤ), x1.length = z1.length →
    dot (x1 ++ x2) (z1 ++ z2) = dot x1 z1 + dot x2 z2
  | [], x2, [], z2, _ => by simp [dot]
  | a :: x1, x2, c :: z1, z2, h => by
    simp only [List.length_cons, Nat.add_right_cancel_iff] at h
    simp only [List.cons_append, dot, dot_append x1 x2 z1 z2 h]; ring
  | [], _, _ :: _, _, h => by simp at h
  | _ :: _, _, [], _, h => by simp at h

lemma dot_allZero : ∀ {x : List ℤ} (z : List ℤ), allZero x = true → dot x z = 0
  | [], _, _ => by simp [dot]
  | _ :: _, [], _ => by simp [dot]
  | a :: x, c :: z, h => by
    simp only [allZero, List.all_cons, Bool.and_eq_true, beq_iff_eq] at h
    have := dot_allZero (x := x) z (by simpa [allZero] using h.2)
    simp [dot, h.1, this]

/-- **Emptiness at a positive scale.** -/
theorem incons_sound {d : ℕ} {A : List (List ℤ)} (hA : Wf (d + 1) A) {μ : List ℤ}
    (h : checkIncons (d + 1) A μ = true) {n : ℕ} (hn : 0 < n) {p : Fin d → ℤ} (hp : OnFlat A n p) : False := by
  simp only [checkIncons, Bool.and_eq_true, beq_iff_eq, bne_iff_ne, ne_eq, Nat.add_sub_cancel] at h
  obtain ⟨⟨hl, hz⟩, hc⟩ := h
  have h0 := dot_combo_zero hA (pn_length p n) hp μ
  set v := combo (d + 1) μ A
  have hv : v = v.take d ++ v.drop d := (List.take_append_drop d v).symm
  have hd : v.drop d = [v.getD d 0] := by
    apply List.ext_getElem (by simp [hl]); intro i h1 h2
    have : i = 0 := by simp at h2; omega
    subst this; simp [List.getElem?_eq_getElem (show d < v.length by omega)]
  rw [hv, hd, pn, dot_append _ _ _ _ (by simp [hl])] at h0
  rw [dot_allZero _ hz] at h0
  simp only [dot, zero_add, add_zero] at h0
  rcases mul_eq_zero.mp h0 with h1 | h1
  · exact hc h1
  · omega

lemma dot_eq_sum : ∀ (x z : List ℤ), x.length = z.length →
    dot x z = ∑ i ∈ Finset.range x.length, x.getD i 0 * z.getD i 0
  | [], [], _ => by simp [dot]
  | a :: x, c :: z, h => by
    simp only [List.length_cons, Nat.add_right_cancel_iff] at h
    rw [dot, dot_eq_sum x z h, List.length_cons, Finset.sum_range_succ']
    simp only [List.getD_cons_succ, List.getD_cons_zero]
    ring
  | [], _ :: _, h => by simp at h
  | _ :: _, [], h => by simp at h

lemma pn_getD_lt {d : ℕ} (p : Fin d → ℤ) (n : ℕ) {i : ℕ} (hi : i < d) : (pn p n).getD i 0 = p ⟨i, hi⟩ := by
  unfold pn
  rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (by simpa using hi)]
  simp [List.getElem?_ofFn, hi]

lemma pn_getD_d {d : ℕ} (p : Fin d → ℤ) (n : ℕ) : (pn p n).getD d 0 = n := by
  simp [pn, List.getD_eq_getElem?_getD, List.getElem?_append_right]

/-- The residual of a row given by a function. -/
lemma dot_map_range {d : ℕ} (p : Fin d → ℤ) (n : ℕ) (f : ℕ → ℤ) :
    dot ((List.range (d + 1)).map f) (pn p n) = ∑ k : Fin d, f k * p k + f d * n := by
  rw [dot_eq_sum _ _ (by simp [pn])]
  simp only [List.length_map, List.length_range]
  rw [Finset.sum_range_succ, pn_getD_d]
  congr 1
  · rw [Finset.sum_fin_eq_sum_range]
    apply Finset.sum_congr rfl; intro i hi
    have hi' := Finset.mem_range.mp hi
    rw [dif_pos hi', pn_getD_lt p n hi']
    simp [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range (show i < d + 1 by omega)]
  · simp [List.getD_eq_getElem?_getD, List.getElem?_map]

lemma simplexRows_length (d : ℕ) : (simplexRows d).length = d + 1 := by simp [simplexRows]

lemma wf_simplexRows (d : ℕ) : Wf (d + 1) (simplexRows d) := by
  intro r hr
  simp only [simplexRows, List.mem_append, List.mem_map, List.mem_range, List.mem_singleton] at hr
  rcases hr with ⟨i, _, rfl⟩ | rfl <;> simp

/-- The residual of a row with two nonzero entries `+1` at `i` and `-1` at `i - 1`. -/
lemma dot_two {d : ℕ} (p : Fin d → ℤ) (n : ℕ) (i : ℕ) (hi : 0 < i) (hid : i ≤ d) :
    dot ((List.range (d + 1)).map (fun k => if k = i then 1 else if k + 1 = i then -1 else 0)) (pn p n) =
      (pn p n).getD i 0 - (pn p n).getD (i - 1) 0 := by
  rw [dot_eq_sum _ _ (by simp [pn]), List.length_map, List.length_range,
    Finset.sum_eq_add_of_mem i (i - 1) (Finset.mem_range.mpr (by omega)) (Finset.mem_range.mpr (by omega))
      (by omega)]
  · simp [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range (show i < d + 1 by omega),
      List.getElem?_range (show i - 1 < d + 1 by omega), (show i - 1 ≠ i by omega),
      (show i - 1 + 1 = i by omega)]
    ring
  · intro k hkr hk
    have hk' := Finset.mem_range.mp hkr
    apply mul_eq_zero_of_left
    simp [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hk', hk.1,
      (show k + 1 ≠ i by omega)]

lemma dot_first {d : ℕ} (p : Fin d → ℤ) (n : ℕ) (hd : 0 < d) :
    dot ((List.range (d + 1)).map (fun k => if k = 0 then 1 else if k + 1 = 0 then -1 else 0)) (pn p n) =
      (pn p n).getD 0 0 := by
  rw [dot_eq_sum _ _ (by simp [pn]), List.length_map, List.length_range,
    Finset.sum_eq_single 0]
  · simp [List.getD_eq_getElem?_getD, List.getElem?_map]
  · intro k hkr hk
    have hk' := Finset.mem_range.mp hkr
    apply mul_eq_zero_of_left
    simp [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hk', hk]
  · intro h; simp at h

/-- The residuals of the simplex rows are positive on the open simplex. -/
lemma lam_simplex {d : ℕ} (hd : 0 < d) {n : ℕ} {p : Fin d → ℤ} (hp : p ∈ S3.Lam d n) :
    ∀ s ∈ simplexRows d, 0 < dot s (pn p n) := by
  simp only [S3.Lam, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_Ioo] at hp
  obtain ⟨hb, hm⟩ := hp
  intro s hs
  simp only [simplexRows, List.mem_append, List.mem_map, List.mem_range, List.mem_singleton] at hs
  rcases hs with ⟨i, hi, rfl⟩ | rfl
  · rcases Nat.eq_zero_or_pos i with h0 | h0
    · subst h0
      rw [dot_first p n hd, pn_getD_lt p n hd]
      exact (hb _).1
    · rw [dot_two p n i h0 (by omega), pn_getD_lt p n hi, pn_getD_lt p n (by omega)]
      have := hm (show (⟨i - 1, by omega⟩ : Fin d) < ⟨i, hi⟩ by simp [Fin.lt_def]; omega)
      linarith
  · have e : (fun k => if k = d then (1 : ℤ) else if k + 1 = d then -1 else 0) =
        (fun k => if k = d then 1 else if k + 1 = d then -1 else 0) := rfl
    rw [dot_two p n d hd le_rfl, pn_getD_d, pn_getD_lt p n (show d - 1 < d by omega)]
    have := (hb ⟨d - 1, by omega⟩).2
    linarith

lemma sum_zipWith_nonneg : ∀ {ν : List ℤ} {S : List (List ℤ)} {z : List ℤ},
    (∀ a ∈ ν, 0 ≤ a) → (∀ s ∈ S, 0 < dot s z) → 0 ≤ (List.zipWith (fun a r => a * dot r z) ν S).sum
  | [], _, _, _, _ => by simp
  | _ :: _, [], _, _, _ => by simp
  | a :: ν, s :: S, z, hν, hS => by
    simp only [List.zipWith_cons_cons, List.sum_cons]
    have h1 := sum_zipWith_nonneg (ν := ν) (S := S) (z := z) (fun x hx => hν x (by simp [hx]))
      (fun x hx => hS x (by simp [hx]))
    have h2 : 0 ≤ a := hν a (by simp)
    have h3 := hS s (by simp)
    nlinarith

lemma sum_zipWith_pos : ∀ {ν : List ℤ} {S : List (List ℤ)} {z : List ℤ}, ν.length = S.length →
    (∀ a ∈ ν, 0 ≤ a) → (∃ a ∈ ν, a ≠ 0) → (∀ s ∈ S, 0 < dot s z) →
    0 < (List.zipWith (fun a r => a * dot r z) ν S).sum
  | [], _, _, _, _, h0, _ => by obtain ⟨a, ha, _⟩ := h0; simp at ha
  | _ :: _, [], _, hl, _, _, _ => by simp at hl
  | a :: ν, s :: S, z, hl, hν, h0, hS => by
    simp only [List.length_cons, Nat.add_right_cancel_iff] at hl
    simp only [List.zipWith_cons_cons, List.sum_cons]
    have ha : 0 ≤ a := hν a (by simp)
    have hs := hS s (by simp)
    have hrest := sum_zipWith_nonneg (ν := ν) (S := S) (z := z) (fun x hx => hν x (by simp [hx]))
      (fun x hx => hS x (by simp [hx]))
    by_cases ha0 : a = 0
    · subst ha0
      obtain ⟨b, hb, hb0⟩ := h0
      rcases List.mem_cons.mp hb with rfl | hb
      · exact absurd rfl hb0
      · have := sum_zipWith_pos (ν := ν) (S := S) (z := z) hl (fun x hx => hν x (by simp [hx]))
          ⟨b, hb, hb0⟩ (fun x hx => hS x (by simp [hx]))
        linarith
    · have : 0 < a * dot s z := mul_pos (lt_of_le_of_ne ha (Ne.symm ha0)) hs
      linarith

/-- The residual of a vector `(0, …, 0, c)`. -/
lemma dot_last {d : ℕ} {v : List ℤ} (hl : v.length = d + 1) (hz : allZero (v.take d) = true) (p : Fin d → ℤ)
    (n : ℕ) : dot v (pn p n) = v.getD d 0 * n := by
  have hd : v.drop d = [v.getD d 0] := by
    apply List.ext_getElem (by simp [hl]); intro i h1 h2
    have : i = 0 := by simp at h2; omega
    subst this; simp [List.getElem?_eq_getElem (show d < v.length by omega)]
  rw [show dot v (pn p n) = dot (v.take d ++ [v.getD d 0]) (pn p n) by rw [← hd, List.take_append_drop],
    pn, dot_append _ _ _ _ (by simp [hl]), dot_allZero _ hz]
  simp [dot]

/-- **Emptiness on the open simplex (Farkas).** -/
theorem farkas_sound' {d : ℕ} (hd : 0 < d) {A : List (List ℤ)} (hA : Wf (d + 1) A) {μ ν : List ℤ}
    (h : checkFarkas d A μ ν = true) {n : ℕ} {p : Fin d → ℤ} (hp : p ∈ S3.Lam d n) (hon : OnFlat A n p) :
    False := by
  simp only [checkFarkas, Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨hnn, hnz⟩, hl⟩, hvl⟩, hz⟩, hc⟩ := h
  have e := dot_last hvl hz p n
  rw [dot_addV _ _ _ (by rw [length_combo _ hA, pn_length]) (by rw [length_combo _ (wf_simplexRows d), pn_length]),
    dot_combo_zero hA (pn_length p n) hon, zero_add, dot_combo _ _ (pn_length p n) _ (wf_simplexRows d)] at e
  have hpos := sum_zipWith_pos (ν := ν) (S := simplexRows d) (z := pn p n) (by rw [hl, simplexRows_length])
    (by simpa [allNonneg] using hnn)
    (by
      by_contra hc'; push Not at hc'
      have : allZero ν = true := by simp [allZero]; intro x hx; exact hc' x hx
      rw [this] at hnz; exact absurd hnz (by simp))
    (lam_simplex hd hp)
  have := mul_nonpos_of_nonpos_of_nonneg hc (Nat.cast_nonneg (α := ℤ) n)
  linarith

/-- **Bounds on the open simplex.** -/
theorem bound_sound {d : ℕ} (hd : 0 < d) {A : List (List ℤ)} (hA : Wf (d + 1) A) {t μ ν : List ℤ}
    (h : checkBound d A t μ ν = true) {n : ℕ} {p : Fin d → ℤ} (hp : p ∈ S3.Lam d n) (hon : OnFlat A n p) :
    0 ≤ dot t (pn p n) := by
  simp only [checkBound, Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨⟨⟨hnn, hl⟩, -⟩, ht⟩ := h
  rw [ht, dot_addV _ _ _ (by rw [length_combo _ hA, pn_length]) (by rw [length_combo _ (wf_simplexRows d), pn_length]),
    dot_combo_zero hA (pn_length p n) hon, zero_add, dot_combo _ _ (pn_length p n) _ (wf_simplexRows d)]
  exact sum_zipWith_nonneg (by simpa [allNonneg] using hnn) (lam_simplex hd hp)

end PolygonLines.FL
