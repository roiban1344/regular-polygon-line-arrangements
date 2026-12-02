import PolygonLines.Union

/-!
# The leaf checks, split into ranges

`checkLeaves` follows from checks of consecutive pieces of the lists (`checkLeaves_of`,
`all_take_step`), so that the kernel can do them in separate declarations.
-/

namespace PolygonLines.FL

/-- The rows of a flat (for fast elaboration of data). -/
structure FRows where
  r : List (List Int)

/-- The check of a leaf and its target. -/
def leafOK (u : UnionData) (Ft : List (List Int) × (Nat × Nat × List (Int × List Int))) : Bool :=
  if Ft.2.1 = 0 then decide (Ft.2.2.1 < u.C.length) &&
    checkSub (u.d + 1) Ft.1 (u.C.getD Ft.2.2.1 CElem.dflt).rows Ft.2.2.2
  else decide (Ft.2.2.1 < u.iso.length) &&
    checkSub (u.d + 1) Ft.1
      (pointRows u.d (u.iso.getD Ft.2.2.1 ([], 1, 0, [])).1 (u.iso.getD Ft.2.2.1 ([], 1, 0, [])).2.1) Ft.2.2.2

/-- The check of the source leaf of a closure element. -/
def srcOK (u : UnionData) (U : List (List (List Int))) (V : CElem) : Bool :=
  decide (V.src < U.length) && checkSub (u.d + 1) V.rows (U.getD V.src []) V.srcCert

/-- The check of the source leaf of an isolated point. -/
def isoSrcOK (u : UnionData) (U : List (List (List Int))) (q : List Int × Nat × Nat × List (Int × List Int)) :
    Bool :=
  decide (q.2.2.1 < U.length) && checkSub (u.d + 1) (pointRows u.d q.1 q.2.1) (U.getD q.2.2.1 []) q.2.2.2

/-- The piece `[a, b)` of a list. -/
def chunk {α : Type*} (l : List α) (a b : ℕ) : List α := (l.drop a).take (b - a)

lemma drop_eq_chunk_append {α : Type*} (l : List α) (a k : ℕ) :
    l.drop a = (l.drop a).take k ++ l.drop (a + k) := by
  rw [← List.drop_drop]; exact (List.take_append_drop _ _).symm

lemma drop_eq_chunk_append' {α : Type*} (l : List α) (a k b : ℕ) (h : a + k = b) :
    l.drop a = (l.drop a).take k ++ l.drop b := by
  rw [← h]; exact drop_eq_chunk_append l a k

lemma all_take_zero {α : Type*} (l : List α) (P : α → Bool) : (l.take 0).all P = true := by simp

lemma all_take_step {α : Type*} {l : List α} {P : α → Bool} {a b : ℕ} (ha : (l.take a).all P = true)
    (hab : a ≤ b) (hc : (chunk l a b).all P = true) : (l.take b).all P = true := by
  unfold chunk at hc
  have : l.take b = l.take a ++ (l.drop a).take (b - a) := by
    rw [show b = a + (b - a) by omega, List.take_add]; simp
  rw [this, List.all_append, ha, hc]; rfl

lemma all_of_take {α : Type*} {l : List α} {P : α → Bool} {N : ℕ} (h : (l.take N).all P = true)
    (hN : l.length ≤ N) : l.all P = true := by
  rwa [List.take_of_length_le hN] at h

/-- **The leaf checks from their parts.** -/
theorem checkLeaves_of {u : UnionData} {U : List (List (List Int))}
    {tgt : List (Nat × Nat × List (Int × List Int))} (hl : U.length = tgt.length)
    (hw : U.all (fun F => F.all (fun r => r.length == u.d + 1)) = true)
    (hz : (U.zip tgt).all (leafOK u) = true) (hs : u.C.all (srcOK u U) = true)
    (hi : u.iso.all (isoSrcOK u U) = true) : checkLeaves u U tgt = true := by
  unfold checkLeaves
  simp only [Bool.and_eq_true, beq_iff_eq]
  exact ⟨⟨⟨⟨hl, hw⟩, hz⟩, hs⟩, hi⟩

/-! ### Leaf checks in one pass over the leaves -/

/-- A closure element (`kind = 0`) or an isolated point (`kind = 1`) contained in a leaf, with the
certificate. -/
structure SrcEnt where
  kind : Nat
  idx : Nat
  cert : List CRow

/-- The check of a source entry of the leaf `F`. -/
def srcEntOK (u : UnionData) (F : List (List Int)) (e : SrcEnt) : Bool :=
  if e.kind = 0 then decide (e.idx < u.C.length) && checkSub (u.d + 1) (u.W e.idx) F (e.cert.map CRow.toPair)
  else decide (e.idx < u.iso.length) && checkSub (u.d + 1) (u.Q e.idx) F (e.cert.map CRow.toPair)

/-- The check of a leaf, its target and its source entries. -/
def leafOK2 (u : UnionData) (x : List (List Int) × (Nat × Nat × List (Int × List Int)) × List SrcEnt) : Bool :=
  x.1.all (fun r => r.length == u.d + 1) && leafOK u (x.1, x.2.1) && x.2.2.all (srcEntOK u x.1)

/-- The bit mask of a list of indices. -/
def maskOf (l : List Nat) : Nat := l.foldl (fun m i => m ||| (2 ^ i)) 0

/-- The indices of the source entries of kind `k`. -/
def srcIdx (srcOf : List (List SrcEnt)) (k : Nat) : List Nat :=
  srcOf.flatMap (fun l => l.filterMap (fun e => if e.kind = k then some e.idx else none))

/-- Every closure element and isolated point is a source entry of some leaf. -/
def coverOK (u : UnionData) (srcOf : List (List SrcEnt)) : Bool :=
  maskOf (srcIdx srcOf 0) == 2 ^ u.C.length - 1 && maskOf (srcIdx srcOf 1) == 2 ^ u.iso.length - 1

lemma testBit_foldl (l : List Nat) (m0 k : Nat) :
    (l.foldl (fun m i => m ||| (2 ^ i)) m0).testBit k = (m0.testBit k || decide (k ∈ l)) := by
  induction l generalizing m0 with
  | nil => simp
  | cons a l ih =>
    rw [List.foldl_cons, ih, Nat.testBit_or, Nat.testBit_two_pow]
    by_cases h : a = k
    · subst h; simp
    · simp [h, Ne.symm h]

lemma mem_of_mask {l : List Nat} {N : Nat} (h : maskOf l = 2 ^ N - 1) {k : Nat} (hk : k < N) : k ∈ l := by
  have := testBit_foldl l 0 k
  unfold maskOf at h
  rw [h, Nat.testBit_two_pow_sub_one] at this
  simpa [hk] using this.symm

lemma mem_srcIdx {srcOf : List (List SrcEnt)} {k i : Nat} (h : i ∈ srcIdx srcOf k) :
    ∃ s < srcOf.length, ∃ e ∈ srcOf[s]!, e.kind = k ∧ e.idx = i := by
  unfold srcIdx at h
  obtain ⟨l, hl, hi⟩ := List.mem_flatMap.mp h
  obtain ⟨e, he, hei⟩ := List.mem_filterMap.mp hi
  obtain ⟨s, hs, rfl⟩ := List.getElem_of_mem hl
  refine ⟨s, hs, e, by simpa [hs] using he, ?_⟩
  split_ifs at hei with hk
  · exact ⟨hk, Option.some.inj hei⟩

section hU2

variable {u : UnionData}

lemma zip3_mem {α β γ : Type*} {U : List α} {T : List β} {S : List γ} {t : ℕ} (h1 : t < U.length)
    (h2 : t < T.length) (h3 : t < S.length) : (U[t], T[t], S[t]) ∈ U.zip (T.zip S) := by
  rw [List.mem_iff_getElem]
  exact ⟨t, by simp [h1, h2, h3], by simp⟩

/-- **The union, from the one-pass checks.** -/
theorem hU2 {U : List (List (List ℤ))} {tgt : List (ℕ × ℕ × List (ℤ × List ℤ))} {srcOf : List (List SrcEnt)}
    (hE : checkElems u = true) (hl : U.length = tgt.length) (hl2 : U.length = srcOf.length)
    (hz : (U.zip (tgt.zip srcOf)).all (leafOK2 u) = true) (hc : coverOK u srcOf = true)
    {n : ℕ} {p : Fin u.d → ℤ} :
    (∃ F ∈ U, OnFlat F n p) ↔
      (∃ i < u.C.length, OnFlat (u.W i) n p) ∨ (∃ q < u.iso.length, OnFlat (u.Q q) n p) := by
  rw [List.all_eq_true] at hz
  unfold coverOK at hc
  simp only [Bool.and_eq_true, beq_iff_eq] at hc
  obtain ⟨hcC, hcI⟩ := hc
  constructor
  · rintro ⟨F, hF, hon⟩
    obtain ⟨t, ht, rfl⟩ := List.getElem_of_mem hF
    have ht' : t < tgt.length := hl ▸ ht
    have ht'' : t < srcOf.length := hl2 ▸ ht
    have hx := hz _ (zip3_mem ht ht' ht'')
    unfold leafOK2 at hx
    simp only [Bool.and_eq_true, List.all_eq_true, beq_iff_eq] at hx
    obtain ⟨⟨hwf, hleaf⟩, -⟩ := hx
    unfold leafOK at hleaf
    simp only at hleaf
    split_ifs at hleaf with h0
    · simp only [Bool.and_eq_true, decide_eq_true_eq] at hleaf
      exact Or.inl ⟨_, hleaf.1, sub_sound hwf hleaf.2 hon⟩
    · simp only [Bool.and_eq_true, decide_eq_true_eq] at hleaf
      exact Or.inr ⟨_, hleaf.1, sub_sound hwf hleaf.2 hon⟩
  · have leafOf : ∀ s (hs : s < srcOf.length) (e : SrcEnt), e ∈ srcOf[s]! →
        ∃ hU : s < U.length, srcEntOK u U[s] e = true := by
      intro s hs e he
      have hU : s < U.length := hl2 ▸ hs
      have hx := hz _ (zip3_mem hU (hl ▸ hU) hs)
      unfold leafOK2 at hx
      simp only [Bool.and_eq_true, List.all_eq_true] at hx
      exact ⟨hU, hx.2 e (by simpa [hs] using he)⟩
    rintro (⟨i, hi, hon⟩ | ⟨q, hq, hon⟩)
    · obtain ⟨s, hs, e, he, hk, hidx⟩ := mem_srcIdx (mem_of_mask hcC hi)
      obtain ⟨hU, hok⟩ := leafOf _ hs e he
      unfold srcEntOK at hok
      rw [if_pos hk, hidx] at hok
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hok
      exact ⟨_, List.getElem_mem hU, sub_sound (elemOK (hd := hE) hi).wf hok.2 hon⟩
    · obtain ⟨s, hs, e, he, hk, hidx⟩ := mem_srcIdx (mem_of_mask hcI hq)
      obtain ⟨hU, hok⟩ := leafOf _ hs e he
      unfold srcEntOK at hok
      rw [if_neg (by omega), hidx] at hok
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hok
      exact ⟨_, List.getElem_mem hU, sub_sound (pointRows_wf _ _ _) hok.2 hon⟩

/-- **The checks give the hypotheses of `mobius_card`** (one-pass leaf checks). -/
theorem mobiusData_of_checks2 {U : List (List (List ℤ))} {tgt : List (ℕ × ℕ × List (ℤ × List ℤ))}
    {srcOf : List (List SrcEnt)}
    (hd : 0 < u.d) (hE : checkElems u = true) (hS : checkSup u = true) (hM : checkMob u = true)
    (hN : ∀ i < u.C.length, checkNotSup u i (i + 1) = true)
    (hP : ∀ i < u.C.length, checkPairs u i (i + 1) = true)
    (hI : ∀ q < u.iso.length, checkIso u q (q + 1) = true) (hs : checkIsoSorted u = true)
    (hl : U.length = tgt.length) (hl2 : U.length = srcOf.length)
    (hz : (U.zip (tgt.zip srcOf)).all (leafOK2 u) = true) (hc : coverOK u srcOf = true) :
    MobiusData u.d u.W u.C.length (leB u.C) (fun j => u.coef.getD j 0) u.Q u.iso.length
      (fun n p => ∃ F ∈ U, OnFlat F n p) where
  hle := fun i hi j hj => le_iff hE hS hd hN hi hj
  hcl := fun i hi j hj n p hp h1 h2 => cl hE hd hP hi hj hp h1 h2
  hmob := fun i hi => mob hS hM hi
  hQW := fun n p hp i hi h1 q hq h2 => FL.hQW hE hd hI hp hi h1 hq h2
  hQQ := fun n p hp q hq q' hq' hne h1 h2 => FL.hQQ hd hI hs hp hq hq' hne h1 h2
  hU := fun n p _ => hU2 hE hl hl2 hz hc

end hU2

end PolygonLines.FL
