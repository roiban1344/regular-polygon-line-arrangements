import PolygonLines.UnionDefs
import PolygonLines.Mobius
import PolygonLines.FlatCount
import Mathlib.Data.List.Enum

/-!
# A union of flats with Möbius coefficients: meaning of the checks

The checks of `UnionDefs` give the hypotheses of `mobius_card` (`mobiusData_of_checks`).
-/

namespace PolygonLines.FL

open Finset

/-- The residual at a rational point, as the residual of the integer point `gn` at the scale `gd`. -/
lemma residAt_eq {d : ℕ} {gn : List ℤ} (hl : gn.length = d) (gd : ℕ) (r : List ℤ) :
    residAt r gn gd = dot r (pn (vecOf d gn) gd) := by
  unfold residAt pn
  rw [ofFn_vecOf hl]

lemma onAt_iff {d : ℕ} {gn : List ℤ} (hl : gn.length = d) (gd : ℕ) (A : List (List ℤ)) :
    onAt A gn gd = true ↔ OnFlat A gd (vecOf d gn) := by
  unfold onAt OnFlat
  simp only [List.all_eq_true, beq_iff_eq]
  exact forall₂_congr (fun r _ => by rw [residAt_eq hl])

lemma inSimplexAt_lam {d : ℕ} (hd : 0 < d) {gn : List ℤ} (hl : gn.length = d) {gd : ℕ}
    (h : inSimplexAt d gn gd = true) : vecOf d gn ∈ S3.Lam d gd := by
  unfold inSimplexAt at h
  simp only [List.all_eq_true, decide_eq_true_eq] at h
  apply simplex_lam hd
  intro s hs; rw [← residAt_eq hl]; exact h s hs

/-- On a point flat `gn / gd`, the residual of any row is `n / gd` times the residual at the point. -/
lemma resid_of_point {d : ℕ} {gn : List ℤ} {gd : ℕ} (hgd : gd ≠ 0) (hl : gn.length = d) {n : ℕ}
    {p : Fin d → ℤ} (hp : OnFlat (pointRows d gn gd) n p) {r : List ℤ} (hr : r.length = d + 1) :
    (gd : ℤ) * dot r (pn p n) = n * residAt r gn gd := by
  have hk : ∀ k : Fin d, (gd : ℤ) * p k = gn.getD k 0 * n := by
    intro k
    have := hp ((List.range (d + 1)).map (fun (i : ℕ) =>
      if i = (k : ℕ) then (gd : ℤ) else if i = d then -(gn.getD k 0) else 0))
      (by simp only [pointRows, List.mem_map, List.mem_range]; exact ⟨k, k.isLt, rfl⟩)
    rw [dot_map_range] at this
    rw [Finset.sum_eq_single k] at this
    · have hdk : d ≠ (k : ℕ) := by omega
      simp [hdk, List.getD_eq_getElem?_getD] at this
      simp [List.getD_eq_getElem?_getD]; linarith
    · intro b _ hb
      have : (b : ℕ) ≠ k := fun h => hb (Fin.ext h)
      simp [this, show (b : ℕ) ≠ d by omega]
    · simp
  have hrt : (r.take d).length = d := by simp [hr]
  have e1 : residAt r gn gd = dot (r.take d) gn + r.getD d 0 * gd := by
    rw [residAt_eq hl, row_resid hr, ofFn_vecOf hl]
  rw [row_resid hr, e1, dot_ofFn _ hrt, dot_eq_sum _ _ (by rw [hrt, hl]), hrt,
    Finset.sum_range (fun k => (r.take d).getD k 0 * gn.getD k 0)]
  rw [mul_add, Finset.mul_sum, mul_add, Finset.mul_sum]
  congr 1
  · apply Finset.sum_congr rfl; intro k _
    rw [show (gd : ℤ) * ((r.take d).getD k 0 * p k) = (r.take d).getD k 0 * ((gd : ℤ) * p k) by ring, hk k]
    ring
  · ring

/-! ### Closure elements -/

/-- The facts checked by `checkCElem`. -/
structure ElemOK (d : ℕ) (V : CElem) : Prop where
  wf : Wf (d + 1) V.rows
  gd0 : V.gd ≠ 0
  gnl : V.gn.length = d
  on : onAt V.rows V.gn V.gd = true
  ins : inSimplexAt d V.gn V.gd = true
  lo : ∀ k < d, 0 < (V.lo.getD k ⟨0, 1, [], []⟩).den ∧
    checkBound d V.rows (lowRow d k (V.lo.getD k ⟨0, 1, [], []⟩)) (V.lo.getD k ⟨0, 1, [], []⟩).μ
      (V.lo.getD k ⟨0, 1, [], []⟩).ν = true
  hi : ∀ k < d, 0 < (V.hi.getD k ⟨0, 1, [], []⟩).den ∧
    checkBound d V.rows (highRow d k (V.hi.getD k ⟨0, 1, [], []⟩)) (V.hi.getD k ⟨0, 1, [], []⟩).μ
      (V.hi.getD k ⟨0, 1, [], []⟩).ν = true

lemma elemOK_of {d : ℕ} {V : CElem} (h : checkCElem d V = true) : ElemOK d V := by
  simp only [checkCElem, Bool.and_eq_true, List.all_eq_true, beq_iff_eq, bne_iff_ne, ne_eq,
    decide_eq_true_eq, List.mem_range] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩ := h
  exact ⟨h1, h2, h3, h4, h5, h8, h9⟩

lemma dot_lowRow {d : ℕ} {k : ℕ} (hk : k < d) (b : Bound) (p : Fin d → ℤ) (n : ℕ) :
    dot (lowRow d k b) (pn p n) = b.den * p ⟨k, hk⟩ - b.num * n := by
  unfold lowRow
  rw [dot_map_range, Finset.sum_eq_single ⟨k, hk⟩]
  · simp [show d ≠ k by omega]; ring
  · intro j _ hj
    have : (j : ℕ) ≠ k := fun h => hj (Fin.ext h)
    simp [this, show (j : ℕ) ≠ d by omega]
  · simp

lemma dot_highRow {d : ℕ} {k : ℕ} (hk : k < d) (b : Bound) (p : Fin d → ℤ) (n : ℕ) :
    dot (highRow d k b) (pn p n) = b.num * n - b.den * p ⟨k, hk⟩ := by
  unfold highRow
  rw [dot_map_range, Finset.sum_eq_single ⟨k, hk⟩]
  · simp [show d ≠ k by omega]; ring
  · intro j _ hj
    have : (j : ℕ) ≠ k := fun h => hj (Fin.ext h)
    simp [this, show (j : ℕ) ≠ d by omega]
  · simp

lemma lo_bound {d : ℕ} (hd : 0 < d) {V : CElem} (H : ElemOK d V) {n : ℕ} {p : Fin d → ℤ}
    (hp : p ∈ S3.Lam d n) (hon : OnFlat V.rows n p) {k : ℕ} (hk : k < d) :
    (V.lo.getD k ⟨0, 1, [], []⟩).num * n ≤ (V.lo.getD k ⟨0, 1, [], []⟩).den * p ⟨k, hk⟩ := by
  have := bound_sound hd H.wf (H.lo k hk).2 hp hon
  rw [dot_lowRow hk] at this; linarith

lemma hi_bound {d : ℕ} (hd : 0 < d) {V : CElem} (H : ElemOK d V) {n : ℕ} {p : Fin d → ℤ}
    (hp : p ∈ S3.Lam d n) (hon : OnFlat V.rows n p) {k : ℕ} (hk : k < d) :
    (V.hi.getD k ⟨0, 1, [], []⟩).den * p ⟨k, hk⟩ ≤ (V.hi.getD k ⟨0, 1, [], []⟩).num * n := by
  have := bound_sound hd H.wf (H.hi k hk).2 hp hon
  rw [dot_highRow hk] at this; linarith

lemma n_pos {d : ℕ} (hd : 0 < d) {n : ℕ} {p : Fin d → ℤ} (hp : p ∈ S3.Lam d n) : 0 < n := by
  simp only [S3.Lam, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_Ioo] at hp
  have := hp.1 ⟨0, hd⟩
  have : (0 : ℤ) < n := by linarith
  exact_mod_cast this

/-- **Separated boxes.** -/
theorem boxSep_sound {d : ℕ} (hd : 0 < d) {V W : CElem} (HV : ElemOK d V) (HW : ElemOK d W)
    (h : boxSep d V W = true) {n : ℕ} {p : Fin d → ℤ} (hp : p ∈ S3.Lam d n) (h1 : OnFlat V.rows n p)
    (h2 : OnFlat W.rows n p) : False := by
  unfold boxSep at h
  simp only [List.any_eq_true, List.mem_range, Bool.or_eq_true, decide_eq_true_eq] at h
  obtain ⟨k, hk, hk'⟩ := h
  have hn : (0 : ℤ) < n := by exact_mod_cast n_pos hd hp
  have a1 := hi_bound hd HV hp h1 hk
  have a2 := lo_bound hd HW hp h2 hk
  have a3 := hi_bound hd HW hp h2 hk
  have a4 := lo_bound hd HV hp h1 hk
  have d1 := (HV.hi k hk).1
  have d2 := (HW.lo k hk).1
  have d3 := (HW.hi k hk).1
  have d4 := (HV.lo k hk).1
  rcases hk' with hk' | hk'
  · nlinarith
  · nlinarith

/-! ### The order -/

section order

variable {u : UnionData}

/-- The flats of the closure. -/
def UnionData.W (u : UnionData) (i : ℕ) : List (List ℤ) := (u.C.getD i CElem.dflt).rows

lemma elem_mem {i : ℕ} (hi : i < u.C.length) : u.C.getD i CElem.dflt ∈ u.C := by
  rw [List.getD_eq_getElem _ _ hi]; exact List.getElem_mem _

lemma zipIdx_mem {i : ℕ} (hi : i < u.C.length) : (u.C.getD i CElem.dflt, i) ∈ u.C.zipIdx := by
  rw [List.mem_iff_getElem]
  refine ⟨i, by simpa using hi, ?_⟩
  simp [List.getElem_zipIdx, List.getElem?_eq_getElem hi]

lemma elemOK {hd : checkElems u = true} {i : ℕ} (hi : i < u.C.length) : ElemOK u.d (u.C.getD i CElem.dflt) := by
  unfold checkElems at hd
  exact elemOK_of (List.all_eq_true.mp hd _ (elem_mem hi))

/-- **The declared order is inclusion.** -/
theorem le_iff (hE : checkElems u = true) (hS : checkSup u = true) (hd : 0 < u.d)
    (hN : ∀ i < u.C.length, checkNotSup u i (i + 1) = true) {i j : ℕ} (hi : i < u.C.length)
    (hj : j < u.C.length) : leB u.C i j = true ↔ Incl u.d (u.W i) (u.W j) := by
  constructor
  · intro h
    unfold leB at h
    simp only [Bool.or_eq_true, beq_iff_eq, List.any_eq_true] at h
    rcases h with rfl | ⟨e, he, hej⟩
    · exact fun n p _ h => h
    · unfold checkSup at hS
      have := List.all_eq_true.mp hS _ (zipIdx_mem hi)
      simp only [Bool.and_eq_true, List.all_eq_true] at this
      have hc := this.1 e he
      simp only [Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne, ne_eq] at hc
      have hej' : e.1 = j := by simpa using hej
      rw [hej'] at hc
      exact fun n p _ hp => sub_sound (elemOK (hd := hE) hi).wf hc.2 hp
  · intro hinc
    by_contra hc
    have hn := hN i hi
    unfold checkNotSup at hn
    have := List.all_eq_true.mp hn _ (zipIdx_mem hi)
    simp only [Bool.or_eq_true, Bool.not_eq_true', Bool.and_eq_false_iff, decide_eq_false_iff_not,
      List.all_eq_true] at this
    rcases this with h1 | h1
    · omega
    · have := h1 _ (zipIdx_mem hj)
      simp only [Bool.or_eq_true, beq_iff_eq, List.any_eq_true, Bool.not_eq_true'] at this
      unfold leB at hc
      simp only [Bool.or_eq_true, beq_iff_eq, List.any_eq_true, not_or, not_exists, not_and] at hc
      rcases this with (h2 | ⟨e, he, hej⟩) | h2
      · exact hc.1 h2
      · exact hc.2 e he hej
      · have HV := elemOK (hd := hE) hi
        have hl := inSimplexAt_lam hd HV.gnl HV.ins
        have hon := (onAt_iff HV.gnl _ _).mp HV.on
        have := hinc _ _ hl hon
        rw [← onAt_iff HV.gnl] at this
        unfold UnionData.W at this
        rw [this] at h2; exact absurd h2 (by simp)

lemma onFlat_append {d n : ℕ} {p : Fin d → ℤ} {A B : List (List ℤ)} (h1 : OnFlat A n p) (h2 : OnFlat B n p) :
    OnFlat (A ++ B) n p := by
  intro r hr
  rcases List.mem_append.mp hr with h | h
  · exact h1 r h
  · exact h2 r h

lemma wf_append {m : ℕ} {A B : List (List ℤ)} (h1 : Wf m A) (h2 : Wf m B) : Wf m (A ++ B) := by
  intro r hr
  rcases List.mem_append.mp hr with h | h
  · exact h1 r h
  · exact h2 r h

/-- **Closure under intersection** for `i < j`. -/
theorem cl_lt (hE : checkElems u = true) (hd : 0 < u.d) (hP : ∀ i < u.C.length, checkPairs u i (i + 1) = true)
    {i j : ℕ} (hi : i < u.C.length) (hj : j < u.C.length) (hij : i < j) {n : ℕ} {p : Fin u.d → ℤ}
    (hp : p ∈ S3.Lam u.d n) (h1 : OnFlat (u.W i) n p) (h2 : OnFlat (u.W j) n p) :
    ∃ l < u.C.length, OnFlat (u.W l) n p ∧ leB u.C l i = true ∧ leB u.C l j = true := by
  have hc := hP i hi
  unfold checkPairs at hc
  have := List.all_eq_true.mp hc _ (zipIdx_mem hi)
  simp only [Bool.or_eq_true, Bool.not_eq_true', Bool.and_eq_false_iff, decide_eq_false_iff_not,
    List.all_eq_true] at this
  rcases this with h0 | h0
  · omega
  have := h0 _ (zipIdx_mem hj)
  simp only [Bool.or_eq_true, decide_eq_false_iff_not, Bool.not_eq_true'] at this
  rcases this with ((((h3 | h3) | h3) | h3) | h3)
  · simp at h3; omega
  · exact ⟨i, hi, h1, by simp [leB], by unfold leB; simp only [h3, Bool.or_true]⟩
  · exact ⟨j, hj, h2, by unfold leB; simp only [h3, Bool.or_true], by simp [leB]⟩
  · exact (boxSep_sound hd (elemOK (hd := hE) hi) (elemOK (hd := hE) hj) h3 hp h1 h2).elim
  · unfold pairOK at h3
    split at h3
    · rename_i pc _
      have hn := n_pos hd hp
      have hon := onFlat_append h1 h2
      have hwf := wf_append (elemOK (hd := hE) hi).wf (elemOK (hd := hE) hj).wf
      split_ifs at h3 with hk1 hk2
      · simp only [Bool.and_eq_true, decide_eq_true_eq] at h3
        obtain ⟨⟨⟨hk, hki⟩, hkj⟩, hsub⟩ := h3
        exact ⟨pc.k, hk, sub_sound hwf hsub hon, hki, hkj⟩
      · exact (incons_sound hwf h3 hn hon).elim
      · exact (farkas_sound' hd hwf h3 hp hon).elim
    · exact absurd h3 (by simp)

/-- **Closure under intersection.** -/
theorem cl (hE : checkElems u = true) (hd : 0 < u.d) (hP : ∀ i < u.C.length, checkPairs u i (i + 1) = true)
    {i j : ℕ} (hi : i < u.C.length) (hj : j < u.C.length) {n : ℕ} {p : Fin u.d → ℤ}
    (hp : p ∈ S3.Lam u.d n) (h1 : OnFlat (u.W i) n p) (h2 : OnFlat (u.W j) n p) :
    ∃ l < u.C.length, OnFlat (u.W l) n p ∧ leB u.C l i = true ∧ leB u.C l j = true := by
  rcases lt_trichotomy i j with h | rfl | h
  · exact cl_lt hE hd hP hi hj h hp h1 h2
  · exact ⟨i, hi, h1, by simp [leB], by simp [leB]⟩
  · obtain ⟨l, hl, h3, h4, h5⟩ := cl_lt hE hd hP hj hi h hp h2 h1
    exact ⟨l, hl, h3, h5, h4⟩

lemma pairwise_of_zip {α : Type*} (f : α → ℕ) : ∀ (l : List α),
    (l.zip l.tail).all (fun ab => decide (f ab.1 < f ab.2)) = true → (l.map f).Pairwise (· < ·)
  | [], _ => List.Pairwise.nil
  | [a], _ => by simp
  | a :: b :: l, h => by
    simp only [List.tail_cons, List.zip_cons_cons, List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at h
    have ih := pairwise_of_zip f (b :: l) (by simpa using h.2)
    rw [List.map_cons]
    refine List.Pairwise.cons (fun c hc => ?_) ih
    rw [List.map_cons] at hc ih
    rcases List.mem_cons.mp hc with rfl | hc
    · exact h.1
    · exact lt_trans h.1 (List.rel_of_pairwise_cons ih hc)

/-- **The Möbius coefficients sum to `1` over the elements above.** -/
theorem mob (hS : checkSup u = true) (hM : checkMob u = true) {i : ℕ} (hi : i < u.C.length) :
    ∑ j ∈ range u.C.length, (if leB u.C i j = true then u.coef.getD j 0 else 0) = 1 := by
  classical
  set sup := (u.C.getD i CElem.dflt).sup with hsup
  set idx := sup.map (·.1) with hidx
  unfold checkSup at hS
  have hS' := List.all_eq_true.mp hS _ (zipIdx_mem hi)
  rw [Bool.and_eq_true] at hS'
  obtain ⟨hS1b, hS2⟩ := hS'
  have hS1 := List.all_eq_true.mp hS1b
  have hlt : ∀ j ∈ idx, j < u.C.length ∧ j ≠ i := by
    intro j hj
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp hj
    have := hS1 e he
    simp only [Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne, ne_eq] at this
    exact ⟨this.1.1, this.1.2⟩
  have hnd : idx.Nodup := by
    have : idx.Pairwise (· < ·) := pairwise_of_zip (fun e => e.1) sup hS2
    exact this.imp (fun h => ne_of_lt h)
  have hset : (range u.C.length).filter (fun j => leB u.C i j = true) = insert i idx.toFinset := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_insert, List.mem_toFinset]
    unfold leB
    simp only [Bool.or_eq_true, beq_iff_eq, List.any_eq_true]
    constructor
    · rintro ⟨-, h | ⟨e, he, hej⟩⟩
      · exact Or.inl h.symm
      · exact Or.inr (List.mem_map.mpr ⟨e, he, by simpa using hej⟩)
    · rintro (rfl | hj)
      · exact ⟨hi, Or.inl rfl⟩
      · obtain ⟨e, he, rfl⟩ := List.mem_map.mp hj
        exact ⟨(hlt _ hj).1, Or.inr ⟨e, he, by simp⟩⟩
  rw [← Finset.sum_filter, hset, Finset.sum_insert (fun h => (hlt i (List.mem_toFinset.mp h)).2 rfl),
    List.sum_toFinset _ hnd]
  unfold checkMob at hM
  simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at hM
  have := hM.2 _ (zipIdx_mem hi)
  simp only [beq_iff_eq] at this
  rw [hidx, List.map_map] at *
  exact this

/-! ### The isolated points -/

lemma ptLt_trans : ∀ (a b c : List ℤ) (d e f : ℕ), 0 < d → 0 < e → 0 < f →
    ptLt a d b e = true → ptLt b e c f = true → ptLt a d c f = true
  | x :: a, y :: b, z :: c, d, e, f, hd, he, hf, h1, h2 => by
    simp only [ptLt, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h1 h2 ⊢
    have hd' : (0 : ℤ) < d := by exact_mod_cast hd
    have he' : (0 : ℤ) < e := by exact_mod_cast he
    have hf' : (0 : ℤ) < f := by exact_mod_cast hf
    rcases h1 with h1 | ⟨h1, h1'⟩ <;> rcases h2 with h2 | ⟨h2, h2'⟩
    · left; nlinarith
    · left; nlinarith
    · left; nlinarith
    · right; exact ⟨by nlinarith, ptLt_trans a b c d e f hd he hf h1' h2'⟩
  | [], _, _, _, _, _, _, _, _, h1, _ => by simp [ptLt] at h1
  | _ :: _, [], _, _, _, _, _, _, _, h1, _ => by simp [ptLt] at h1
  | _ :: _, _ :: _, [], _, _, _, _, _, _, _, h2 => by simp [ptLt] at h2

lemma ptLt_irrefl : ∀ (a b : List ℤ) (d e : ℕ), (∀ k < a.length, a.getD k 0 * e = b.getD k 0 * d) →
    ptLt a d b e = false
  | x :: a, y :: b, d, e, h => by
    have h0 := h 0 (by simp)
    simp only [List.getD_cons_zero] at h0
    simp only [ptLt, h0, lt_self_iff_false, decide_false, Bool.false_or, decide_true, Bool.true_and]
    exact ptLt_irrefl a b d e (fun k hk => by have := h (k + 1) (by simp; omega); simpa using this)
  | [], _, _, _, _ => by simp [ptLt]
  | _ :: _, [], _, _, _ => by simp [ptLt]


/-- The flat of the isolated point `q`. -/
def UnionData.Q (u : UnionData) (q : ℕ) : List (List ℤ) :=
  pointRows u.d (u.iso.getD q ([], 1, 0, [])).1 (u.iso.getD q ([], 1, 0, [])).2.1

lemma iso_mem {q : ℕ} (hq : q < u.iso.length) : u.iso.getD q ([], 1, 0, []) ∈ u.iso := by
  rw [List.getD_eq_getElem _ _ hq]; exact List.getElem_mem _

lemma iso_zipIdx_mem {q : ℕ} (hq : q < u.iso.length) : (u.iso.getD q ([], 1, 0, []), q) ∈ u.iso.zipIdx := by
  rw [List.mem_iff_getElem]
  refine ⟨q, by simpa using hq, ?_⟩
  simp [List.getElem_zipIdx, List.getElem?_eq_getElem hq]

lemma iso_facts (hI : ∀ q < u.iso.length, checkIso u q (q + 1) = true) {q : ℕ} (hq : q < u.iso.length) :
    (u.iso.getD q ([], 1, 0, [])).2.1 ≠ 0 ∧ (u.iso.getD q ([], 1, 0, [])).1.length = u.d ∧
    ∀ W ∈ u.C, onAt W.rows (u.iso.getD q ([], 1, 0, [])).1 (u.iso.getD q ([], 1, 0, [])).2.1 = false := by
  have := hI q hq
  unfold checkIso at this
  have := List.all_eq_true.mp this _ (iso_zipIdx_mem hq)
  simp only [Bool.or_eq_true, Bool.not_eq_true', Bool.and_eq_false_iff, decide_eq_false_iff_not,
    Bool.and_eq_true, bne_iff_ne, ne_eq, beq_iff_eq, List.all_eq_true, Bool.not_eq_true'] at this
  rcases this with h | h
  · omega
  · exact ⟨h.1.1.1, h.1.1.2, h.2⟩

/-- **Isolated points are on no closure element.** -/
theorem hQW (hE : checkElems u = true) (hd : 0 < u.d)
    (hI : ∀ q < u.iso.length, checkIso u q (q + 1) = true) {n : ℕ} {p : Fin u.d → ℤ}
    (hp : p ∈ S3.Lam u.d n) {i : ℕ} (hi : i < u.C.length) (h1 : OnFlat (u.W i) n p) {q : ℕ}
    (hq : q < u.iso.length) (h2 : OnFlat (u.Q q) n p) : False := by
  obtain ⟨hgd, hl, hon⟩ := iso_facts hI hq
  have := hon _ (elem_mem hi)
  have hn : (0 : ℤ) < n := by exact_mod_cast n_pos hd hp
  have hall : onAt (u.C.getD i CElem.dflt).rows (u.iso.getD q ([], 1, 0, [])).1
      (u.iso.getD q ([], 1, 0, [])).2.1 = true := by
    unfold onAt
    rw [List.all_eq_true]
    intro r hr
    have e := resid_of_point hgd hl h2 ((elemOK (hd := hE) hi).wf r hr)
    rw [h1 r hr, mul_zero] at e
    simp only [beq_iff_eq]
    rcases mul_eq_zero.mp e.symm with h | h
    · omega
    · exact h
  rw [hall] at this; exact absurd this (by simp)

/-- Strictly sorted points are pairwise strictly ordered. -/
lemma sorted_lt (hd0 : ∀ x ∈ u.iso, 0 < x.2.1) (hs : checkIsoSorted u = true) :
    ∀ a b, a < b → b < u.iso.length →
      ptLt (u.iso.getD a ([], 1, 0, [])).1 (u.iso.getD a ([], 1, 0, [])).2.1
        (u.iso.getD b ([], 1, 0, [])).1 (u.iso.getD b ([], 1, 0, [])).2.1 = true := by
  intro a b hab hb
  unfold checkIsoSorted at hs
  rw [List.all_eq_true] at hs
  have step : ∀ c, c + 1 < u.iso.length →
      ptLt (u.iso.getD c ([], 1, 0, [])).1 (u.iso.getD c ([], 1, 0, [])).2.1
        (u.iso.getD (c + 1) ([], 1, 0, [])).1 (u.iso.getD (c + 1) ([], 1, 0, [])).2.1 = true := by
    intro c hc
    have := hs (u.iso[c], u.iso[c + 1]) (by
      rw [List.mem_iff_getElem]
      refine ⟨c, by simp; omega, ?_⟩
      simp [List.getElem_zip])
    rw [List.getD_eq_getElem _ _ (by omega), List.getD_eq_getElem _ _ hc]
    exact this
  induction b, hab using Nat.le_induction with
  | base => exact step a hb
  | succ b hab ih =>
    have := ih (by omega)
    exact ptLt_trans _ _ _ _ _ _ (hd0 _ (iso_mem (by omega))) (hd0 _ (iso_mem (by omega)))
      (hd0 _ (iso_mem hb)) this (step b hb)


lemma pointRows_wf (d : ℕ) (gn : List ℤ) (gd : ℕ) : Wf (d + 1) (pointRows d gn gd) := by
  intro r hr
  simp only [pointRows, List.mem_map, List.mem_range] at hr
  obtain ⟨k, _, rfl⟩ := hr
  simp

/-- On a point flat, the coordinates are determined. -/
lemma point_coord {d : ℕ} {gn : List ℤ} {gd n : ℕ} {p : Fin d → ℤ} (hp : OnFlat (pointRows d gn gd) n p)
    (k : Fin d) : (gd : ℤ) * p k = gn.getD k 0 * n := by
  have := hp ((List.range (d + 1)).map (fun (i : ℕ) =>
    if i = (k : ℕ) then (gd : ℤ) else if i = d then -(gn.getD k 0) else 0))
    (by simp only [pointRows, List.mem_map, List.mem_range]; exact ⟨k, k.isLt, rfl⟩)
  rw [dot_map_range, Finset.sum_eq_single k] at this
  · have hdk : d ≠ (k : ℕ) := by omega
    simp [hdk, List.getD_eq_getElem?_getD] at this
    simp [List.getD_eq_getElem?_getD]; linarith
  · intro b _ hb
    have : (b : ℕ) ≠ k := fun h => hb (Fin.ext h)
    simp [this, show (b : ℕ) ≠ d by omega]
  · simp

/-- **Distinct isolated points have no common point.** -/
theorem hQQ (hd : 0 < u.d) (hI : ∀ q < u.iso.length, checkIso u q (q + 1) = true)
    (hs : checkIsoSorted u = true) {n : ℕ} {p : Fin u.d → ℤ} (hp : p ∈ S3.Lam u.d n) {q q' : ℕ}
    (hq : q < u.iso.length) (hq' : q' < u.iso.length) (hne : q ≠ q') (h1 : OnFlat (u.Q q) n p)
    (h2 : OnFlat (u.Q q') n p) : False := by
  have hd0 : ∀ x ∈ u.iso, 0 < x.2.1 := by
    intro x hx
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hx
    have := (iso_facts hI hj).1
    rw [List.getD_eq_getElem _ _ hj] at this
    omega
  have hn : (0 : ℤ) < n := by exact_mod_cast n_pos hd hp
  have heq : ∀ a b, a < u.iso.length → b < u.iso.length → OnFlat (u.Q a) n p → OnFlat (u.Q b) n p →
      ∀ k < (u.iso.getD a ([], 1, 0, [])).1.length,
        (u.iso.getD a ([], 1, 0, [])).1.getD k 0 * (u.iso.getD b ([], 1, 0, [])).2.1 =
          (u.iso.getD b ([], 1, 0, [])).1.getD k 0 * (u.iso.getD a ([], 1, 0, [])).2.1 := by
    intro a b ha hb ka kb k hk
    have hla := (iso_facts hI ha).2.1
    have e1 := point_coord ka ⟨k, by omega⟩
    have e2 := point_coord kb ⟨k, by omega⟩
    simp only at e1 e2
    have : ((u.iso.getD a ([], 1, 0, [])).1.getD k 0 * (u.iso.getD b ([], 1, 0, [])).2.1 -
        (u.iso.getD b ([], 1, 0, [])).1.getD k 0 * (u.iso.getD a ([], 1, 0, [])).2.1) * n = 0 := by
      linear_combination -((u.iso.getD b ([], 1, 0, [])).2.1 : ℤ) * e1 + ((u.iso.getD a ([], 1, 0, [])).2.1 : ℤ) * e2
    rcases mul_eq_zero.mp this with h | h
    · linarith
    · omega
  rcases Nat.lt_or_gt_of_ne hne with h | h
  · have := sorted_lt hd0 hs q q' h hq'
    rw [ptLt_irrefl _ _ _ _ (heq q q' hq hq' h1 h2)] at this
    exact absurd this (by simp)
  · have := sorted_lt hd0 hs q' q h hq
    rw [ptLt_irrefl _ _ _ _ (heq q' q hq' hq h2 h1)] at this
    exact absurd this (by simp)

/-- **The union.** -/
theorem hU {U : List (List (List ℤ))} {tgt : List (ℕ × ℕ × List (ℤ × List ℤ))}
    (hE : checkElems u = true) (hL : checkLeaves u U tgt = true) {n : ℕ} {p : Fin u.d → ℤ} :
    (∃ F ∈ U, OnFlat F n p) ↔
      (∃ i < u.C.length, OnFlat (u.W i) n p) ∨ (∃ q < u.iso.length, OnFlat (u.Q q) n p) := by
  unfold checkLeaves at hL
  simp only [Bool.and_eq_true, beq_iff_eq] at hL
  obtain ⟨⟨⟨⟨hl, hwf⟩, htgt⟩, hsrc⟩, hisrc⟩ := hL
  rw [List.all_eq_true] at hwf htgt hsrc hisrc
  have hU_mem : ∀ t < U.length, U.getD t [] ∈ U := by
    intro t ht; rw [List.getD_eq_getElem _ _ ht]; exact List.getElem_mem _
  constructor
  · rintro ⟨F, hF, hon⟩
    obtain ⟨t, ht, rfl⟩ := List.getElem_of_mem hF
    have hwfF : Wf (u.d + 1) U[t] := by
      have := hwf _ hF
      simp only [List.all_eq_true, beq_iff_eq] at this
      exact this
    have ht' : t < tgt.length := hl ▸ ht
    have := htgt (U[t], tgt[t]) (List.mem_iff_getElem.mpr ⟨t, by simp [ht, ht'], by simp⟩)
    simp only at this
    split_ifs at this with h0
    · simp only [Bool.and_eq_true, decide_eq_true_eq] at this
      exact Or.inl ⟨_, this.1, sub_sound hwfF this.2 hon⟩
    · simp only [Bool.and_eq_true, decide_eq_true_eq] at this
      exact Or.inr ⟨_, this.1, sub_sound hwfF this.2 hon⟩
  · rintro (⟨i, hi, hon⟩ | ⟨q, hq, hon⟩)
    · have := hsrc _ (elem_mem hi)
      simp only [Bool.and_eq_true, decide_eq_true_eq] at this
      exact ⟨_, hU_mem _ this.1, sub_sound (elemOK (hd := hE) hi).wf this.2 hon⟩
    · have := hisrc _ (iso_mem hq)
      simp only [Bool.and_eq_true, decide_eq_true_eq] at this
      exact ⟨_, hU_mem _ this.1, sub_sound (pointRows_wf _ _ _) this.2 hon⟩

/-- **The checks give the hypotheses of `mobius_card`.** -/
theorem mobiusData_of_checks {U : List (List (List ℤ))} {tgt : List (ℕ × ℕ × List (ℤ × List ℤ))}
    (hd : 0 < u.d) (hE : checkElems u = true) (hS : checkSup u = true) (hM : checkMob u = true)
    (hN : ∀ i < u.C.length, checkNotSup u i (i + 1) = true)
    (hP : ∀ i < u.C.length, checkPairs u i (i + 1) = true)
    (hI : ∀ q < u.iso.length, checkIso u q (q + 1) = true) (hs : checkIsoSorted u = true)
    (hL : checkLeaves u U tgt = true) :
    MobiusData u.d u.W u.C.length (leB u.C) (fun j => u.coef.getD j 0) u.Q u.iso.length
      (fun n p => ∃ F ∈ U, OnFlat F n p) where
  hle := fun i hi j hj => le_iff hE hS hd hN hi hj
  hcl := fun i hi j hj n p hp h1 h2 => cl hE hd hP hi hj hp h1 h2
  hmob := fun i hi => mob hS hM hi
  hQW := fun n p hp i hi h1 q hq h2 => hQW hE hd hI hp hi h1 hq h2
  hQQ := fun n p hp q hq q' hq' hne h1 h2 => hQQ hd hI hs hp hq hq' hne h1 h2
  hU := fun n p _ => hU hE hL

/-- Range checks give the checks of each index. -/
lemma notSup_of_range {a b : ℕ} (h : checkNotSup u a b = true) {i : ℕ} (ha : a ≤ i) (hb : i < b) :
    checkNotSup u i (i + 1) = true := by
  unfold checkNotSup at h ⊢
  rw [List.all_eq_true] at h ⊢
  intro x hx
  have := h x hx
  simp only [Bool.or_eq_true, Bool.not_eq_true', Bool.and_eq_false_iff, decide_eq_false_iff_not] at this ⊢
  by_cases hxi : x.2 = i
  · rcases this with h' | h'
    · omega
    · exact Or.inr h'
  · left; omega

lemma pairs_of_range {a b : ℕ} (h : checkPairs u a b = true) {i : ℕ} (ha : a ≤ i) (hb : i < b) :
    checkPairs u i (i + 1) = true := by
  unfold checkPairs at h ⊢
  rw [List.all_eq_true] at h ⊢
  intro x hx
  have := h x hx
  simp only [Bool.or_eq_true, Bool.not_eq_true', Bool.and_eq_false_iff, decide_eq_false_iff_not] at this ⊢
  by_cases hxi : x.2 = i
  · rcases this with h' | h'
    · omega
    · exact Or.inr h'
  · left; omega

lemma iso_of_range {a b : ℕ} (h : checkIso u a b = true) {i : ℕ} (ha : a ≤ i) (hb : i < b) :
    checkIso u i (i + 1) = true := by
  unfold checkIso at h ⊢
  rw [List.all_eq_true] at h ⊢
  intro x hx
  have := h x hx
  simp only [Bool.or_eq_true, Bool.not_eq_true', Bool.and_eq_false_iff, decide_eq_false_iff_not] at this ⊢
  by_cases hxi : x.2 = i
  · rcases this with h' | h'
    · omega
    · exact Or.inr h'
  · left; omega

end order

end PolygonLines.FL
