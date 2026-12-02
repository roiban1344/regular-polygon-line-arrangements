import PolygonLines.FlatCnt
import PolygonLines.LeavesSplit

/-!
# Counting the points of a union off a hyperplane

With the counting data of the closure elements and of the isolated points (`CntEntry`), the number of
points of the union off a hyperplane `H` is the closed formula `unionFn` (`card_union_eq`).
-/

namespace PolygonLines.FL

open Finset

deriving instance Inhabited for CntEntry

/-- The check of the counting data of a closure element. -/
def checkCnt (d : ℕ) (Hrow : List ℤ) (V : CElem) (c : ℤ) (e : CntEntry) : Bool :=
  if e.kind = 0 then c == 0
  else if e.kind = 1 then checkSub (d + 1) V.rows [Hrow] e.Hcert
  else e.kind == 2 && e.W.R == V.rows && checkFlatCnt d e.W && checkFlatCnt d e.WH &&
    e.WH.R.all (fun r => r.length == d + 1) &&
    checkSub (d + 1) (V.rows ++ [Hrow]) e.WH.R e.certA && checkSub (d + 1) e.WH.R (V.rows ++ [Hrow]) e.certB

/-- The check of the counting data of an isolated point. -/
def checkCntIso (d : ℕ) (Hrow : List ℤ) (q : List ℤ × ℕ × ℕ × List (ℤ × List ℤ)) (e : CntEntry) : Bool :=
  if e.kind = 1 then residAt Hrow q.1 q.2.1 == 0
  else e.kind == 2 && e.W.R == pointRows d q.1 q.2.1 && checkFlatCnt d e.W && residAt Hrow q.1 q.2.1 != 0

/-- The value of a closure element. -/
def entVal (d : ℕ) (e : CntEntry) (n : ℕ) : ℤ :=
  if e.kind = 2 then cntFn d e.W n - cntFn d e.WH n else 0

/-- The value of an isolated point. -/
def isoVal (d : ℕ) (e : CntEntry) (n : ℕ) : ℤ := if e.kind = 2 then cntFn d e.W n else 0

/-- The closed formula. -/
def unionFn (u : UnionData) (es is : List CntEntry) (n : ℕ) : ℤ :=
  ((u.coef.zip es).map (fun ce => ce.1 * entVal u.d ce.2 n)).sum + (is.map (fun e => isoVal u.d e n)).sum

lemma card_split {α : Type*} (s : Finset α) (A B : α → Prop) [DecidablePred A] [DecidablePred B] :
    ((s.filter (fun p => A p ∧ ¬ B p)).card : ℤ) =
      (s.filter A).card - (s.filter (fun p => A p ∧ B p)).card := by
  have := Finset.card_filter_add_card_filter_not (s := s.filter A) (p := B)
  rw [Finset.filter_filter, Finset.filter_filter] at this
  push_cast [← this]; ring

lemma onFlat_append_iff {d n : ℕ} {p : Fin d → ℤ} {A B : List (List ℤ)} :
    OnFlat (A ++ B) n p ↔ OnFlat A n p ∧ OnFlat B n p := by
  unfold OnFlat
  simp only [List.mem_append]
  constructor
  · intro h; exact ⟨fun r hr => h r (Or.inl hr), fun r hr => h r (Or.inr hr)⟩
  · rintro ⟨h1, h2⟩ r (hr | hr); exacts [h1 r hr, h2 r hr]

lemma E_congr {d : ℕ} {R1 R2 : List (List ℤ)} {n : ℕ} (h : ∀ p : Fin d → ℤ, OnFlat R1 n p ↔ OnFlat R2 n p) :
    E d R1 n = E d R2 n := by
  classical
  unfold E
  congr 1
  exact Finset.filter_congr (fun p _ => h p)

/-- **A closure element off `H`.** -/
theorem card_elem {d : ℕ} (hd0 : 0 < d) {Hrow : List ℤ} (hH : Hrow.length = d + 1) {V : CElem}
    (hV : ElemOK d V) {c : ℤ} {e : CntEntry} (h : checkCnt d Hrow V c e = true) {n : ℕ} (hn : 0 < n) :
    c * (((S3.Lam d n).filter (fun p => OnFlat V.rows n p ∧ ¬ OnFlat [Hrow] n p)).card : ℤ) =
      c * entVal d e n := by
  classical
  unfold checkCnt at h
  by_cases h0 : e.kind = 0
  · rw [if_pos h0] at h
    simp only [beq_iff_eq] at h
    simp [h]
  rw [if_neg h0] at h
  by_cases h1 : e.kind = 1
  · rw [if_pos h1] at h
    have hz : ((S3.Lam d n).filter (fun p => OnFlat V.rows n p ∧ ¬ OnFlat [Hrow] n p)).card = 0 := by
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro p _ ⟨h1', h2'⟩
      exact h2' (sub_sound hV.wf h h1')
    unfold entVal
    rw [hz, if_neg (by omega)]
    simp
  rw [if_neg h1] at h
  simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨hk2, hR⟩, hW⟩, hWH⟩, hwf⟩, hA⟩, hB⟩ := h
  congr 1
  rw [card_split]
  have e1 : ((S3.Lam d n).filter (OnFlat V.rows n)).card = E d e.W.R n := by
    rw [hR]; unfold E; rfl
  have hwfH : Wf (d + 1) (V.rows ++ [Hrow]) := by
    intro r hr
    rcases List.mem_append.mp hr with hr | hr
    · exact hV.wf r hr
    · simp at hr; rw [hr]; exact hH
  have hwfW : Wf (d + 1) e.WH.R := fun r hr => by simpa using hwf r hr
  have e2 : ((S3.Lam d n).filter (fun p => OnFlat V.rows n p ∧ OnFlat [Hrow] n p)).card = E d e.WH.R n := by
    unfold E
    congr 1
    apply Finset.filter_congr
    intro p _
    rw [← onFlat_append_iff]
    exact ⟨fun h' => sub_sound hwfH hA h', fun h' => sub_sound hwfW hB h'⟩
  rw [e1, e2, E_eq_cntFn hd0 hW hn, E_eq_cntFn hd0 hWH hn]
  unfold entVal
  rw [if_pos hk2]

/-- **An isolated point off `H`.** -/
theorem card_isoPt {d : ℕ} (hd0 : 0 < d) {Hrow : List ℤ} (hH : Hrow.length = d + 1)
    {q : List ℤ × ℕ × ℕ × List (ℤ × List ℤ)} (hgd : q.2.1 ≠ 0) (hl : q.1.length = d) {e : CntEntry}
    (h : checkCntIso d Hrow q e = true) {n : ℕ} (hn : 0 < n) :
    (((S3.Lam d n).filter (fun p => OnFlat (pointRows d q.1 q.2.1) n p ∧ ¬ OnFlat [Hrow] n p)).card : ℤ) =
      isoVal d e n := by
  unfold checkCntIso at h
  have hres : ∀ p : Fin d → ℤ, OnFlat (pointRows d q.1 q.2.1) n p →
      (q.2.1 : ℤ) * dot Hrow (FL.pn p n) = n * residAt Hrow q.1 q.2.1 :=
    fun p hp => resid_of_point hgd hl hp hH
  by_cases h1 : e.kind = 1
  · rw [if_pos h1] at h
    simp only [beq_iff_eq] at h
    unfold isoVal; rw [if_neg (by omega)]
    rw [Nat.cast_eq_zero, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro p _ ⟨hp1, hp2⟩
    apply hp2
    intro r hr
    simp only [List.mem_singleton] at hr; subst hr
    have := hres p hp1
    rw [h, mul_zero] at this
    rcases mul_eq_zero.mp this with h' | h'
    · exact absurd (by exact_mod_cast h') hgd
    · exact h'
  · rw [if_neg h1] at h
    simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne, ne_eq] at h
    obtain ⟨⟨⟨h2, hR⟩, hW⟩, hne⟩ := h
    unfold isoVal; rw [if_pos h2]
    rw [← E_eq_cntFn hd0 hW hn, hR]
    unfold E
    congr 2
    apply Finset.filter_congr
    intro p _
    constructor
    · exact fun h' => h'.1
    · intro hp1
      refine ⟨hp1, fun hp2 => hne ?_⟩
      have := hres p hp1
      rw [hp2 Hrow (by simp), mul_zero] at this
      have hn' : (n : ℤ) ≠ 0 := by exact_mod_cast hn.ne'
      rcases mul_eq_zero.mp this.symm with h' | h'
      · exact absurd h' hn'
      · exact h'

lemma sum_zip_range {α β : Type*} (l1 : List α) (l2 : List β) (h : l1.length = l2.length) (a0 : α) (b0 : β)
    (f : α → β → ℤ) : ((l1.zip l2).map (fun x => f x.1 x.2)).sum =
      ∑ i ∈ Finset.range l1.length, f (l1.getD i a0) (l2.getD i b0) := by
  induction l1 generalizing l2 with
  | nil => simp
  | cons a l1 ih =>
    cases l2 with
    | nil => simp at h
    | cons b l2 =>
      simp only [List.length_cons, Nat.add_right_cancel_iff] at h
      simp only [List.zip_cons_cons, List.map_cons, List.sum_cons, List.length_cons,
        Finset.sum_range_succ', List.getD_cons_succ, List.getD_cons_zero, ih l2 h]
      ring

lemma sum_map_range' {α : Type*} (l : List α) (a0 : α) (f : α → ℤ) :
    (l.map f).sum = ∑ i ∈ Finset.range l.length, f (l.getD i a0) := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons, Finset.sum_range_succ', List.getD_cons_succ,
      List.getD_cons_zero, ih]
    ring

/-- **The number of points of the union off `H`**, from the Möbius data. -/
theorem card_union_eq_of {u : UnionData} {U : List (List (List ℤ))} {Hrow : List ℤ} {es is : List CntEntry}
    (hd : 0 < u.d) (hH : Hrow.length = u.d + 1) (hE : checkElems u = true) (hM : checkMob u = true)
    (hI : ∀ q < u.iso.length, checkIso u q (q + 1) = true)
    (HM : MobiusData u.d u.W u.C.length (leB u.C) (fun j => u.coef.getD j 0) u.Q u.iso.length
      (fun n p => ∃ F ∈ U, OnFlat F n p))
    (hesl : es.length = u.C.length) (hisl : is.length = u.iso.length)
    (hC : ∀ i < u.C.length, checkCnt u.d Hrow (u.C.getD i CElem.dflt) (u.coef.getD i 0) (es.getD i default) = true)
    (hQ : ∀ q < u.iso.length, checkCntIso u.d Hrow (u.iso.getD q ([], 1, 0, [])) (is.getD q default) = true)
    {n : ℕ} (hn : 0 < n) :
    (((S3.Lam u.d n).filter (fun p => (∃ F ∈ U, OnFlat F n p) ∧ ¬ OnFlat [Hrow] n p)).card : ℤ) =
      unionFn u es is n := by
  classical
  have := mobius_card HM n (fun p => ¬ OnFlat [Hrow] n p)
  rw [this]
  have hcl : u.coef.length = u.C.length := by
    unfold checkMob at hM; simp only [Bool.and_eq_true, beq_iff_eq] at hM; exact hM.1
  unfold unionFn
  congr 1
  · rw [sum_zip_range u.coef es (by rw [hcl, hesl]) 0 default (fun c e => c * entVal u.d e n), hcl]
    apply Finset.sum_congr rfl
    intro i hi
    have hi' := Finset.mem_range.mp hi
    exact card_elem hd hH (elemOK (hd := hE) hi') (hC i hi') hn
  · rw [sum_map_range' is default (fun e => isoVal u.d e n), hisl]
    apply Finset.sum_congr rfl
    intro q hq
    have hq' := Finset.mem_range.mp hq
    obtain ⟨hgd, hl, -⟩ := iso_facts hI hq'
    exact card_isoPt hd hH hgd hl (hQ q hq') hn

/-- **The number of points of the union off `H`.** -/
theorem card_union_eq {u : UnionData} {U : List (List (List ℤ))} {tgt : List (ℕ × ℕ × List (ℤ × List ℤ))}
    {Hrow : List ℤ} {es is : List CntEntry}
    (hd : 0 < u.d) (hH : Hrow.length = u.d + 1) (hE : checkElems u = true) (hS : checkSup u = true)
    (hM : checkMob u = true)
    (hN : ∀ i < u.C.length, checkNotSup u i (i + 1) = true)
    (hP : ∀ i < u.C.length, checkPairs u i (i + 1) = true)
    (hI : ∀ q < u.iso.length, checkIso u q (q + 1) = true) (hs : checkIsoSorted u = true)
    (hL : checkLeaves u U tgt = true)
    (hesl : es.length = u.C.length) (hisl : is.length = u.iso.length)
    (hC : ∀ i < u.C.length, checkCnt u.d Hrow (u.C.getD i CElem.dflt) (u.coef.getD i 0) (es.getD i default) = true)
    (hQ : ∀ q < u.iso.length, checkCntIso u.d Hrow (u.iso.getD q ([], 1, 0, [])) (is.getD q default) = true)
    {n : ℕ} (hn : 0 < n) :
    (((S3.Lam u.d n).filter (fun p => (∃ F ∈ U, OnFlat F n p) ∧ ¬ OnFlat [Hrow] n p)).card : ℤ) =
      unionFn u es is n :=
  card_union_eq_of hd hH hE hM hI (mobiusData_of_checks hd hE hS hM hN hP hI hs hL) hesl hisl hC hQ hn

/-- The counting checks of the closure elements, as one pass. -/
def cntPass (u : UnionData) (Hrow : List ℤ) (x : (CElem × ℤ) × CntEntry) : Bool := checkCnt u.d Hrow x.1.1 x.1.2 x.2

/-- The counting checks of the isolated points, as one pass. -/
def cntIsoPass (u : UnionData) (Hrow : List ℤ) (x : (List ℤ × ℕ × ℕ × List (ℤ × List ℤ)) × CntEntry) : Bool :=
  checkCntIso u.d Hrow x.1 x.2

lemma cnt_of_pass {u : UnionData} {Hrow : List ℤ} {es : List CntEntry} (hl : es.length = u.C.length)
    (hc : u.coef.length = u.C.length) (h : ((u.C.zip u.coef).zip es).all (cntPass u Hrow) = true) :
    ∀ i < u.C.length, checkCnt u.d Hrow (u.C.getD i CElem.dflt) (u.coef.getD i 0) (es.getD i default) = true := by
  intro i hi
  have hm : ((u.C[i], u.coef[i]'(hc ▸ hi)), es[i]'(hl ▸ hi)) ∈ (u.C.zip u.coef).zip es := by
    rw [List.mem_iff_getElem]; exact ⟨i, by simp [hi, hl, hc], by simp⟩
  have := List.all_eq_true.mp h _ hm
  unfold cntPass at this
  rwa [List.getD_eq_getElem _ _ hi, List.getD_eq_getElem _ _ (hc ▸ hi), List.getD_eq_getElem _ _ (hl ▸ hi)]

lemma cntIso_of_pass {u : UnionData} {Hrow : List ℤ} {is : List CntEntry} (hl : is.length = u.iso.length)
    (h : (u.iso.zip is).all (cntIsoPass u Hrow) = true) :
    ∀ q < u.iso.length, checkCntIso u.d Hrow (u.iso.getD q ([], 1, 0, [])) (is.getD q default) = true := by
  intro q hq
  have hm : (u.iso[q], is[q]'(hl ▸ hq)) ∈ u.iso.zip is := by
    rw [List.mem_iff_getElem]; exact ⟨q, by simp [hq, hl], by simp⟩
  have := List.all_eq_true.mp h _ hm
  unfold cntIsoPass at this
  rwa [List.getD_eq_getElem _ _ hq, List.getD_eq_getElem _ _ (hl ▸ hq)]

/-- Equal filters have equal cardinalities, whatever the decidability instances. -/
lemma card_filter_congr' {α : Type*} {s : Finset α} {P Q : α → Prop} {iP : DecidablePred P} {iQ : DecidablePred Q}
    (h : ∀ x ∈ s, P x ↔ Q x) : (@Finset.filter α P iP s).card = (@Finset.filter α Q iQ s).card := by
  congr 1; exact Finset.filter_congr h

end PolygonLines.FL
