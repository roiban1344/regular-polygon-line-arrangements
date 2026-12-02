import PolygonLines.Lift

/-!
# One step of the nested lists: pairs of flats

For `j ≥ 4` the positions `p ∈ Lam d n` (`d = 2j - 1`) of a nested list are concurrent iff the first
`j - 1` lines are (`δ p`, positions without `u_{j-1}, v_{j-1}`) and the lines `0, 1, j - 1` are (`ψ p`).
Given flats `UA` covering the first condition and `V` covering the second, the pairs `(A, F)` give
flats `A ∘ δ ∩ F ∘ ψ`. Most pairs are empty because the outer coordinates `o = (p₀, p_{d-2}, p_{d-1})`
disagree: each flat has equations on `o` (`hull`; three of them fix a point, the `key`), and points
with different keys are put into different groups. The remaining pairs have certificates
(`checkPairC`). The result: `stepJ_iff`.
-/

namespace PolygonLines.FL

/-! ### Selections -/

/-- `δ`: drop the coordinates `j - 2` and `j - 1` (`u_{j-1}`, `v_{j-1}`). -/
def sigD (j : ℕ) (i : ℕ) : ℕ := if i < j - 2 then i else i + 2

/-- `ψ`: the coordinates `u₁, u_{j-1}, v_{j-1}, v₁, v₀`. -/
def sigP (j : ℕ) (i : ℕ) : ℕ := [0, j - 2, j - 1, 2 * j - 3, 2 * j - 2].getD i 0

/-- The outer coordinates `p₀, p_{m-2}, p_{m-1}` of `Lam m`. -/
def sigO (m : ℕ) (i : ℕ) : ℕ := [0, m - 2, m - 1].getD i 0

lemma sigD_lt {j : ℕ} (hj : 3 ≤ j) : ∀ i < 2 * j - 3, sigD j i < 2 * j - 1 := by
  intro i hi; unfold sigD; split_ifs <;> omega

lemma sigD_mono {j : ℕ} : ∀ i k, i < k → k < 2 * j - 3 → sigD j i < sigD j k := by
  intro i k h _; unfold sigD; split_ifs <;> omega

lemma sigP_lt {j : ℕ} (hj : 3 ≤ j) : ∀ i < 5, sigP j i < 2 * j - 1 := by
  intro i hi; interval_cases i <;> simp [sigP] <;> omega

lemma sigP_mono {j : ℕ} (hj : 3 ≤ j) : ∀ i k, i < k → k < 5 → sigP j i < sigP j k := by
  intro i k h hk; interval_cases k <;> interval_cases i <;> simp [sigP] <;> omega

lemma sigO_lt {m : ℕ} (hm : 3 ≤ m) : ∀ i < 3, sigO m i < m := by
  intro i hi; interval_cases i <;> simp [sigO] <;> omega

/-- The outer coordinates. -/
def outer {d : ℕ} (p : Fin d → ℤ) : Fin 3 → ℤ := selT 3 (sigO d) p

lemma outer_selD {j : ℕ} (hj : 3 ≤ j) (p : Fin (2 * j - 1) → ℤ) :
    outer (selT (2 * j - 3) (sigD j) p) = outer p := by
  funext i
  have hi := i.isLt
  unfold outer selT
  rw [dif_pos (sigO_lt (by omega) i hi), dif_pos (sigO_lt (by omega) i hi)]
  rw [dif_pos (sigD_lt hj _ (sigO_lt (by omega) i hi))]
  congr 1; ext
  simp only
  interval_cases (i : ℕ) <;> simp [sigO, sigD] <;> (try split_ifs) <;> omega

lemma outer_selP {j : ℕ} (hj : 3 ≤ j) (p : Fin (2 * j - 1) → ℤ) : outer (selT 5 (sigP j) p) = outer p := by
  funext i
  have hi := i.isLt
  unfold outer selT
  rw [dif_pos (sigO_lt (by omega) i hi), dif_pos (sigO_lt (by omega) i hi)]
  rw [dif_pos (sigP_lt hj _ (sigO_lt (by omega) i hi))]
  congr 1; ext
  simp only
  interval_cases (i : ℕ) <;> simp [sigO, sigP] <;> omega

/-- `l[i]` (or `d`), by structural recursion (cheap in the kernel, unlike `List.getD`). -/
def nthD {α : Type*} : List α → ℕ → α → α
  | [], _, d => d
  | a :: _, 0, _ => a
  | _ :: l, n + 1, d => nthD l n d

lemma nthD_eq {α : Type*} (l : List α) (i : ℕ) (d : α) : nthD l i d = l.getD i d := by
  induction l generalizing i with
  | nil => simp [nthD]
  | cons a l ih => cases i <;> simp [nthD, ih]

/-- A binary tree (Braun tree: index `0` at the root, odd indices on the left, even on the right). -/
inductive BT (α : Type) where
  | leaf : BT α
  | node : BT α → α → BT α → BT α

/-- The element of index `i` (or `d`). -/
def btGet {α : Type} : BT α → ℕ → α → α
  | .leaf, _, d => d
  | .node l x r, i, d => if i = 0 then x else if i % 2 = 1 then btGet l (i / 2) d else btGet r (i / 2 - 1) d

/-- The tree has the elements of the list at their indices. -/
def treeOK {α : Type} [DecidableEq α] (l : List α) (t : BT α) (d : α) : Bool :=
  l.zipIdx.all (fun xi => decide (btGet t xi.2 d = xi.1))

lemma treeOK_get {α : Type} [DecidableEq α] {l : List α} {t : BT α} {d : α} (h : treeOK l t d = true) {i : ℕ}
    (hi : i < l.length) : btGet t i d = l.getD i d := by
  unfold treeOK at h
  have hm : (l[i], i) ∈ l.zipIdx := by
    rw [List.mem_iff_getElem]; exact ⟨i, by simpa using hi, by simp [List.getElem_zipIdx]⟩
  have := List.all_eq_true.mp h _ hm
  simp only [decide_eq_true_eq] at this
  rw [this, List.getD_eq_getElem _ _ hi]

deriving instance DecidableEq for CRow

/-! ### Keys and hulls -/

/-- A pair `(a, f)` with its certificate: `0` kept, `1` inconsistent, `2` Farkas, `3` inside `H`,
`4` the hulls are inconsistent, `5` different keys. -/
structure PairC where
  f : Nat
  kind : Nat
  μ : List Int
  ν : List Int
  cert : List CRow
deriving Inhabited, DecidableEq

/-- The equations of a flat on its outer coordinates: a point `gn / gd` (`pt`) or rows `hull`, with
the certificate that they follow from the rows of the flat; the group of the key; and (on the side
of `UA`) the pairs. -/
structure KeyI where
  pt : Bool
  gn : List Int
  gd : Int
  hull : List (List Int)
  cert : List CRow
  grp : Nat
  pairs : List PairC
  rows : List (List Int)
deriving Inhabited, DecidableEq

/-- A group of points of `V` with the same code. -/
structure Grp where
  code : Int
  fs : List Nat
deriving Inhabited, DecidableEq

/-- The rows on the outer coordinates. -/
def hullOf (k : KeyI) : List (List ℤ) :=
  if k.pt then [[k.gd, 0, 0, -k.gn.getD 0 0], [0, k.gd, 0, -k.gn.getD 1 0], [0, 0, k.gd, -k.gn.getD 2 0]]
  else k.hull

/-- The check of the key of a flat `A` on `Lam m`. -/
def keyOK (m : ℕ) (A : List (List ℤ)) (k : KeyI) : Bool :=
  (!k.pt || (decide (0 < k.gd) && k.gn.length == 3)) && (hullOf k).all (fun h => h.length == 4) &&
  checkSub (m + 1) A ((hullOf k).map (liftSel m 3 (sigO m))) (k.cert.map CRow.toPair)

lemma wf_hullOf {k : KeyI} (h : (hullOf k).all (fun h => h.length == 4) = true) : Wf 4 (hullOf k) := by
  intro r hr; have := List.all_eq_true.mp h r hr; simpa using this

/-- The outer coordinates of a point of `A` satisfy the hull. -/
lemma key_onFlat {m : ℕ} (hm : 3 ≤ m) {A : List (List ℤ)} (hA : Wf (m + 1) A) {k : KeyI} (h : keyOK m A k = true)
    {n : ℕ} {q : Fin m → ℤ} (hq : OnFlat A n q) : OnFlat (hullOf k) n (outer q) := by
  unfold keyOK at h
  simp only [Bool.and_eq_true] at h
  obtain ⟨⟨-, hw⟩, hs⟩ := h
  have := sub_sound hA hs hq
  exact (onFlat_liftSel (sigO_lt hm) (wf_hullOf hw) n q).mp this

/-! ### The code of a key -/

/-- The code of a key: `⌊2520 gn_i / gd⌋` in base `10⁴`. -/
def keyCode (k : KeyI) : ℤ :=
  (2520 * k.gn.getD 0 0 / k.gd) * 100000000 + (2520 * k.gn.getD 1 0 / k.gd) * 10000 + 2520 * k.gn.getD 2 0 / k.gd

lemma ediv_eq_of_mul_eq {a b c e : ℤ} (hb : 0 < b) (he : 0 < e) (h : a * e = c * b) : a / b = c / e := by
  have h1 := Int.ediv_mul_le a hb.ne'
  have h2 := Int.lt_ediv_add_one_mul_self a hb
  have h3 := Int.ediv_mul_le c he.ne'
  have h4 := Int.lt_ediv_add_one_mul_self c he
  have k1 : a / b * b * e ≤ c * b := by rw [← h]; exact mul_le_mul_of_nonneg_right h1 he.le
  have k2 : c / e * e * b ≤ a * e := by rw [h]; exact mul_le_mul_of_nonneg_right h3 hb.le
  have k3 : a * e < (a / b + 1) * b * e := mul_lt_mul_of_pos_right h2 he
  have k4 : c * b < (c / e + 1) * e * b := mul_lt_mul_of_pos_right h4 hb
  have l1 : a / b < c / e + 1 := by
    by_contra hc; push Not at hc
    have : (c / e + 1) * e * b ≤ a / b * b * e := by
      have := mul_le_mul_of_nonneg_right hc (mul_nonneg he.le hb.le); nlinarith
    linarith
  have l2 : c / e < a / b + 1 := by
    by_contra hc; push Not at hc
    have : (a / b + 1) * b * e ≤ c / e * e * b := by
      have := mul_le_mul_of_nonneg_right hc (mul_nonneg he.le hb.le); nlinarith
    linarith
  omega

/-- A point on two key flats: the keys have the same code. -/
lemma keyCode_eq {ka kf : KeyI} (ha : ka.pt = true) (hf : kf.pt = true) (ha0 : 0 < ka.gd) (hf0 : 0 < kf.gd)
    {n : ℕ} (hn : 0 < n) {o : Fin 3 → ℤ} (h1 : OnFlat (hullOf ka) n o) (h2 : OnFlat (hullOf kf) n o) :
    keyCode ka = keyCode kf := by
  have hn' : (n : ℤ) ≠ 0 := by exact_mod_cast hn.ne'
  have eq : ∀ i : Fin 3, ka.gn.getD i 0 * kf.gd = kf.gn.getD i 0 * ka.gd := by
    intro i
    have r1 : ka.gd * o i = ka.gn.getD i 0 * n := by
      have := h1 ((hullOf ka).getD i []) (by
        unfold hullOf; rw [if_pos ha]; fin_cases i <;> simp)
      unfold hullOf at this; rw [if_pos ha] at this
      fin_cases i <;> simp [pn, dot, Fin.sum_univ_three] at this ⊢ <;> linarith
    have r2 : kf.gd * o i = kf.gn.getD i 0 * n := by
      have := h2 ((hullOf kf).getD i []) (by
        unfold hullOf; rw [if_pos hf]; fin_cases i <;> simp)
      unfold hullOf at this; rw [if_pos hf] at this
      fin_cases i <;> simp [pn, dot, Fin.sum_univ_three] at this ⊢ <;> linarith
    apply mul_right_cancel₀ hn'
    have : ka.gn.getD i 0 * n * kf.gd = kf.gn.getD i 0 * n * ka.gd := by
      rw [← r1, ← r2]; ring
    linarith
  unfold keyCode
  have c : ∀ i : Fin 3, 2520 * ka.gn.getD i 0 / ka.gd = 2520 * kf.gn.getD i 0 / kf.gd := by
    intro i
    apply ediv_eq_of_mul_eq ha0 hf0
    have := eq i; linear_combination 2520 * this
  have c0 := c 0; have c1 := c 1; have c2 := c 2
  simp only [Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two] at c0 c1 c2
  rw [c0, c1, c2]

/-! ### The checks of a step -/

/-- The hyperplane of parallel outer lines on `Lam d`: `p₀ + p_{d-2} - p_{d-1} = 0`. -/
def hRow (d : ℕ) : List ℤ :=
  (List.range (d + 1)).map (fun k => if k = 0 then 1 else if k = d - 2 then 1 else if k = d - 1 then -1 else 0)

/-- The rows of the pair `(A, F)` on `Lam (2j - 1)`. -/
def combRows (j : ℕ) (A F : List (List ℤ)) : List (List ℤ) :=
  A.map (liftSel (2 * j - 1) (2 * j - 3) (sigD j)) ++ F.map (liftSel (2 * j - 1) 5 (sigP j))

/-- The check of a pair certificate. -/
def checkPairC (j : ℕ) (A : List (List ℤ)) (ka : KeyI) (V : List (List (List ℤ))) (perF : List KeyI)
    (FT : BT KeyI) (pc : PairC) : Bool :=
  let kf := btGet FT pc.f default
  let F := kf.rows
  if pc.kind = 0 then decide (pc.f < perF.length)
  else if pc.kind = 1 then checkIncons (2 * j - 1 + 1) (combRows j A F) pc.μ
  else if pc.kind = 2 then checkFarkas (2 * j - 1) (combRows j A F) pc.μ pc.ν
  else if pc.kind = 3 then checkSub (2 * j - 1 + 1) (combRows j A F) [hRow (2 * j - 1)] (pc.cert.map CRow.toPair)
  else if pc.kind = 4 then checkIncons 4 (hullOf ka ++ hullOf kf) pc.μ
  else ka.pt && kf.pt && keyCode ka != keyCode kf

/-- `det [[a, b], [c, e]]`. -/
def det2 (a b c e : ℤ) : ℤ := a * e - b * c

/-- `det` of the first three columns of three rows. -/
def det3 (r0 r1 r2 : List ℤ) : ℤ :=
  r0.getD 0 0 * det2 (r1.getD 1 0) (r1.getD 2 0) (r2.getD 1 0) (r2.getD 2 0) -
  r0.getD 1 0 * det2 (r1.getD 0 0) (r1.getD 2 0) (r2.getD 0 0) (r2.getD 2 0) +
  r0.getD 2 0 * det2 (r1.getD 0 0) (r1.getD 1 0) (r2.getD 0 0) (r2.getD 1 0)

/-- The `2 × 2` minor of the first three columns of two rows, without column `c`. -/
def minor2 (r1 r2 : List ℤ) (c : ℕ) : ℤ :=
  match c with
  | 0 => det2 (r1.getD 1 0) (r1.getD 2 0) (r2.getD 1 0) (r2.getD 2 0)
  | 1 => det2 (r1.getD 0 0) (r1.getD 2 0) (r2.getD 0 0) (r2.getD 2 0)
  | _ => det2 (r1.getD 0 0) (r1.getD 1 0) (r2.getD 0 0) (r2.getD 1 0)

/-- Candidate combinations killing the first three columns (by cofactors). -/
def hullMu (R : List (List ℤ)) : List (List ℤ) :=
  match R with
  | [r0, r1] => [[r1.getD 0 0, -r0.getD 0 0], [r1.getD 1 0, -r0.getD 1 0], [r1.getD 2 0, -r0.getD 2 0]]
  | [r0, r1, r2] => [0, 1, 2].map (fun c =>
      let s : ℤ := if c = 1 then -1 else 1
      [s * minor2 r1 r2 c, -s * minor2 r0 r2 c, s * minor2 r0 r1 c])
  | [r0, r1, r2, r3] => [[-det3 r1 r2 r3, det3 r0 r2 r3, -det3 r0 r1 r3, det3 r0 r1 r2]]
  | _ => []

/-- The hulls are inconsistent (a combination with a computed coefficient vector). -/
def hullIncons (ka kf : KeyI) : Bool :=
  (hullMu (hullOf ka ++ hullOf kf)).any (fun μ => checkIncons 4 (hullOf ka ++ hullOf kf) μ)

/-- `f` has a pair certificate. -/
def inPairs (ps : List PairC) (f : ℕ) : Bool := ps.any (fun pc => pc.f == f)

/-- The hull of `kh` excludes the key of `kp`. -/
def hullSep (kh kp : KeyI) : Bool := (hullOf kh).any (fun h => dot h (kp.gn ++ [kp.gd]) != 0)

/-- Strictly increasing. -/
def sortedB : List ℤ → Bool
  | a :: b :: l => decide (a < b) && sortedB (b :: l)
  | _ => true

/-- The flats of `V` that are not points, with their indices. -/
def nonPts (V : List (List (List ℤ))) (perF : List KeyI) : List (ℕ × KeyI) :=
  ((V.zip perF).zipIdx).filterMap (fun x => if x.1.2.pt then none else some (x.2, x.1.2))

/-- The flats of `V` that are points, with their indices. -/
def pts (V : List (List (List ℤ))) (perF : List KeyI) : List (ℕ × KeyI) :=
  ((V.zip perF).zipIdx).filterMap (fun x => if x.1.2.pt then some (x.2, x.1.2) else none)

/-- The check of a flat of `UA`. -/
def aOK (j : ℕ) (G : List Grp) (GT : BT Grp) (V : List (List (List ℤ))) (perF : List KeyI) (FT : BT KeyI)
    (NF PF : List (ℕ × KeyI)) (A : List (List ℤ)) (ka : KeyI) : Bool :=
  keyOK (2 * j - 3) A ka && A.all (fun r => r.length == 2 * j - 2) &&
  (!ka.pt || (decide (ka.grp < G.length) && (btGet GT ka.grp default).code == keyCode ka &&
      (btGet GT ka.grp default).fs.all (inPairs ka.pairs))) &&
  NF.all (fun fk => (ka.pt && hullSep fk.2 ka) || (!ka.pt && hullIncons ka fk.2) || inPairs ka.pairs fk.1) &&
  (ka.pt || PF.all (fun fk => hullSep ka fk.2 || inPairs ka.pairs fk.1)) &&
  ka.pairs.all (checkPairC j A ka V perF FT)

/-- The check of a flat of `V`. -/
def fOK (G : List Grp) (GT : BT Grp) (x : (List (List ℤ) × KeyI) × ℕ) : Bool :=
  keyOK 5 x.1.1 x.1.2 && x.1.1.all (fun r => r.length == 6) && x.1.2.rows == x.1.1 &&
  (!x.1.2.pt || (decide (x.1.2.grp < G.length) && (btGet GT x.1.2.grp default).code == keyCode x.1.2 &&
      (btGet GT x.1.2.grp default).fs.contains x.2))

/-- The global checks of a step (the flats of `UA` are checked separately, in pieces). -/
def stepGlobal (G : List Grp) (GT : BT Grp) (V : List (List (List ℤ))) (perF : List KeyI) (FT : BT KeyI) :
    Bool :=
  V.length == perF.length && sortedB (G.map (·.code)) && treeOK G GT default && treeOK perF FT default &&
    ((V.zip perF).zipIdx).all (fOK G GT)

/-- The flats of the kept pairs. -/
def stepOut (j : ℕ) (UA : List (List (List ℤ))) (perA : List KeyI) (FT : BT KeyI) :
    List (List (List ℤ)) :=
  (UA.zip perA).flatMap (fun x => (x.2.pairs.filter (fun pc => pc.kind == 0)).map
    (fun pc => combRows j x.1 (btGet FT pc.f default).rows))

/-! ### Soundness of a step -/

lemma key_point {k : KeyI} (hk : k.pt = true) {n : ℕ} {o : Fin 3 → ℤ} (h : OnFlat (hullOf k) n o) (i : Fin 3) :
    k.gd * o i = k.gn.getD i 0 * n := by
  have := h ((hullOf k).getD i []) (by unfold hullOf; rw [if_pos hk]; fin_cases i <;> simp)
  unfold hullOf at this; rw [if_pos hk] at this
  fin_cases i <;> simp [pn, dot, Fin.sum_univ_three] at this ⊢ <;> linarith

/-- The hull of `kh` cannot exclude the key of `kp` if both contain the outer point. -/
lemma hullSep_false {kh kp : KeyI} (hp : kp.pt = true) (hl : kp.gn.length = 3)
    (hw : Wf 4 (hullOf kh)) {n : ℕ} (hn : 0 < n) {o : Fin 3 → ℤ}
    (h1 : OnFlat (hullOf kh) n o) (h2 : OnFlat (hullOf kp) n o) : hullSep kh kp = false := by
  unfold hullSep
  rw [List.any_eq_false]
  intro h hh
  simp only [bne_iff_ne, ne_eq, Decidable.not_not]
  have e := h1 h hh
  have k0 := key_point hp h2 0
  have k1 := key_point hp h2 1
  have k2 := key_point hp h2 2
  have hn' : (n : ℤ) ≠ 0 := by exact_mod_cast hn.ne'
  obtain ⟨g0, g1, g2, hg⟩ : ∃ g0 g1 g2, kp.gn = [g0, g1, g2] := by
    match kp.gn, hl with
    | [g0, g1, g2], _ => exact ⟨g0, g1, g2, rfl⟩
  have hl4 := hw h hh
  match h, hl4 with
  | [a, b, c, e4], _ =>
    rw [hg] at k0 k1 k2 ⊢
    simp [pn, dot] at e k0 k1 k2 ⊢
    apply mul_left_cancel₀ hn'
    have : (n : ℤ) * (a * g0 + (b * g1 + (c * g2 + e4 * kp.gd))) =
        kp.gd * (a * o 0 + (b * o 1 + (c * o 2 + e4 * n))) := by
      linear_combination (-a) * k0 + (-b) * k1 + (-c) * k2
    linear_combination this + kp.gd * e

lemma sortedB_pairwise : ∀ l : List ℤ, sortedB l = true → l.Pairwise (· < ·)
  | [], _ => List.Pairwise.nil
  | [a], _ => List.pairwise_singleton _ _
  | a :: b :: l, h => by
    simp only [sortedB, Bool.and_eq_true, decide_eq_true_eq] at h
    have ih := sortedB_pairwise (b :: l) h.2
    refine List.Pairwise.cons (fun c hc => ?_) ih
    rcases List.mem_cons.mp hc with rfl | hc
    · exact h.1
    · exact lt_trans h.1 (List.rel_of_pairwise_cons ih hc)

lemma grp_inj {G : List Grp} (hs : sortedB (G.map (·.code)) = true) {i k : ℕ} (hi : i < G.length)
    (hk : k < G.length) (h : (G.getD i default).code = (G.getD k default).code) : i = k := by
  have hnd : (G.map (·.code)).Nodup := (sortedB_pairwise _ hs).imp (fun h => ne_of_lt h)
  rw [List.getD_eq_getElem _ _ hi, List.getD_eq_getElem _ _ hk] at h
  have := (List.Nodup.getElem_inj_iff hnd (i := i) (j := k) (hi := by simpa using hi)
    (hj := by simpa using hk)).mp (by simpa using h)
  exact this

lemma zip_mem {α β : Type*} {l1 : List α} {l2 : List β} {t : ℕ} (h1 : t < l1.length) (h2 : t < l2.length) :
    (l1[t], l2[t]) ∈ l1.zip l2 := by
  rw [List.mem_iff_getElem]; exact ⟨t, by simp [h1, h2], by simp⟩

lemma zipIdx_zip_mem {α β : Type*} {l1 : List α} {l2 : List β} {t : ℕ} (h1 : t < l1.length) (h2 : t < l2.length) :
    ((l1[t], l2[t]), t) ∈ (l1.zip l2).zipIdx := by
  rw [List.mem_iff_getElem]
  exact ⟨t, by simp [h1, h2], by simp [List.getElem_zipIdx]⟩

lemma onFlat_comb {j : ℕ} (hj : 4 ≤ j) {A F : List (List ℤ)} (hA : Wf (2 * j - 2) A) (hF : Wf 6 F)
    {n : ℕ} {p : Fin (2 * j - 1) → ℤ} :
    OnFlat (combRows j A F) n p ↔
      OnFlat A n (selT (2 * j - 3) (sigD j) p) ∧ OnFlat F n (selT 5 (sigP j) p) := by
  unfold combRows
  rw [onFlat_append_iff, onFlat_liftSel (sigD_lt (by omega)) (by rw [show 2 * j - 3 + 1 = 2 * j - 2 by omega]; exact hA),
    onFlat_liftSel (sigP_lt (by omega)) hF]

lemma wf_comb (j : ℕ) (A F : List (List ℤ)) : Wf (2 * j - 1 + 1) (combRows j A F) := by
  intro r hr
  unfold combRows at hr
  rcases List.mem_append.mp hr with h | h
  · exact wf_liftSel _ _ _ _ r h
  · exact wf_liftSel _ _ _ _ r h

/-- **One step.** For positions off `H`, the first `j - 1` lines lie on a flat of `UA` and the lines
`0, 1, j - 1` on a flat of `V` iff the positions lie on a flat of the kept pairs. -/
theorem stepJ_iff {j : ℕ} (hj : 4 ≤ j) {UA V : List (List (List ℤ))} {perA perF : List KeyI}
    {G : List Grp} {GT : BT Grp} {FT : BT KeyI} (hl : UA.length = perA.length)
    (hg : stepGlobal G GT V perF FT = true)
    (ha : (UA.zip perA).all (fun x => aOK j G GT V perF FT (nonPts V perF) (pts V perF) x.1 x.2) = true)
    {n : ℕ} (hn : 0 < n) {p : Fin (2 * j - 1) → ℤ} (hp : p ∈ S3.Lam (2 * j - 1) n)
    (hH : ¬ OnFlat [hRow (2 * j - 1)] n p) :
    ((∃ A ∈ UA, OnFlat A n (selT (2 * j - 3) (sigD j) p)) ∧ (∃ F ∈ V, OnFlat F n (selT 5 (sigP j) p))) ↔
      ∃ Gf ∈ stepOut j UA perA FT, OnFlat Gf n p := by
  unfold stepGlobal at hg
  simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at hg
  obtain ⟨⟨⟨⟨hlV, hsort⟩, hGT⟩, hFT⟩, hfs⟩ := hg
  rw [List.all_eq_true] at ha
  constructor
  · rintro ⟨⟨A, hA, hAon⟩, ⟨F, hF, hFon⟩⟩
    obtain ⟨a, haL, rfl⟩ := List.getElem_of_mem hA
    obtain ⟨f, hfL, rfl⟩ := List.getElem_of_mem hF
    have haL' : a < perA.length := hl ▸ haL
    have hfL' : f < perF.length := hlV ▸ hfL
    have hxa := ha _ (zip_mem haL haL')
    have hxf := hfs _ (zipIdx_zip_mem hfL hfL')
    simp only at hxa
    set ka := perA[a]
    set kf := perF[f]
    unfold aOK at hxa
    simp only [Bool.and_eq_true, List.all_eq_true, beq_iff_eq, Bool.or_eq_true, Bool.not_eq_true',
      decide_eq_true_eq] at hxa
    obtain ⟨⟨⟨⟨⟨hkeyA, hwA⟩, hgrpA⟩, hNF⟩, hPF⟩, hpairs⟩ := hxa
    unfold fOK at hxf
    simp only [Bool.and_eq_true, List.all_eq_true, beq_iff_eq, Bool.or_eq_true, Bool.not_eq_true',
      decide_eq_true_eq] at hxf
    obtain ⟨⟨⟨hkeyF, hwF⟩, hrows⟩, hgrpF⟩ := hxf
    have hwA' : Wf (2 * j - 3 + 1) UA[a] := fun r hr => by have := hwA r hr; omega
    have hwF' : Wf (5 + 1) V[f] := fun r hr => by have := hwF r hr; simpa using this
    have hoA : OnFlat (hullOf ka) n (outer p) := by
      rw [← outer_selD (by omega)]; exact key_onFlat (by omega) hwA' hkeyA hAon
    have hoF : OnFlat (hullOf kf) n (outer p) := by
      rw [← outer_selP (by omega)]; exact key_onFlat (by omega) hwF' hkeyF hFon
    have kA := hkeyA; have kF := hkeyF
    unfold keyOK at kA kF
    simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_eq, beq_iff_eq] at kA kF
    obtain ⟨⟨kA1, kA2⟩, -⟩ := kA
    obtain ⟨⟨kF1, kF2⟩, -⟩ := kF
    have hwhA := wf_hullOf kA2
    have hwhF := wf_hullOf kF2
    -- the pair is listed
    have hin : inPairs ka.pairs f = true := by
      by_cases pa : ka.pt = true <;> by_cases pf : kf.pt = true
      · have ga := (kA1.resolve_left (by simp [pa]))
        have gf := (kF1.resolve_left (by simp [pf]))
        have hc := keyCode_eq pa pf ga.1 gf.1 hn hoA hoF
        obtain ⟨⟨hga, hca⟩, hall⟩ := hgrpA.resolve_left (by simp [pa])
        obtain ⟨⟨hgf, hcf⟩, hcont⟩ := hgrpF.resolve_left (by simp [pf])
        rw [treeOK_get hGT hga] at hca hall
        rw [treeOK_get hGT hgf] at hcf hcont
        have := grp_inj hsort hga hgf (by rw [hca, hcf, hc])
        rw [this] at hall
        exact hall f (by simpa using hcont)
      · have hmem : (f, kf) ∈ nonPts V perF := by
          unfold nonPts; rw [List.mem_filterMap]
          exact ⟨_, zipIdx_zip_mem hfL hfL', by simp only [kf] at pf; simp [pf, kf]⟩
        rcases hNF _ hmem with (h | h) | h
        · have := hullSep_false pa (kA1.resolve_left (by simp [pa])).2 hwhF hn hoF hoA
          simp [this] at h
        · simp [pa] at h
        · exact h
      · have hmem : (f, kf) ∈ pts V perF := by
          unfold pts; rw [List.mem_filterMap]
          exact ⟨_, zipIdx_zip_mem hfL hfL', by simp only [kf] at pf; simp [pf, kf]⟩
        rcases hPF.resolve_left (by simpa using pa) _ hmem with h | h
        · have := hullSep_false pf (kF1.resolve_left (by simp [pf])).2 hwhA hn hoA hoF
          simp [this] at h
        · exact h
      · have hmem : (f, kf) ∈ nonPts V perF := by
          unfold nonPts; rw [List.mem_filterMap]
          exact ⟨_, zipIdx_zip_mem hfL hfL', by simp only [kf] at pf; simp [pf, kf]⟩
        rcases hNF _ hmem with (h | h) | h
        · simp [pa] at h
        · exfalso
          have hinc := h.2
          unfold hullIncons at hinc
          obtain ⟨μ, -, hμ⟩ := List.any_eq_true.mp hinc
          have hw : Wf (3 + 1) (hullOf ka ++ hullOf kf) := by
            intro r hr
            rcases List.mem_append.mp hr with h' | h'
            · exact hwhA r h'
            · exact hwhF r h'
          exact incons_sound hw hμ hn (onFlat_append_iff.mpr ⟨hoA, hoF⟩)
        · exact h
    unfold inPairs at hin
    obtain ⟨pc, hpc, hpcf⟩ := List.any_eq_true.mp hin
    simp only [beq_iff_eq] at hpcf
    have hcheck := hpairs pc hpc
    unfold checkPairC at hcheck
    simp only [hpcf] at hcheck
    rw [treeOK_get hFT hfL', List.getD_eq_getElem _ _ hfL'] at hcheck
    rw [show perF[f].rows = V[f] from hrows] at hcheck
    have hcomb : OnFlat (combRows j UA[a] V[f]) n p := (onFlat_comb hj hwA (fun r hr => by
      have := hwF r hr; simpa using this)).mpr ⟨hAon, hFon⟩
    by_cases k0 : pc.kind = 0
    · refine ⟨combRows j UA[a] V[f], ?_, hcomb⟩
      unfold stepOut
      rw [List.mem_flatMap]
      refine ⟨(UA[a], ka), zip_mem haL haL', ?_⟩
      rw [List.mem_map]
      refine ⟨pc, List.mem_filter.mpr ⟨hpc, by simp [k0]⟩, ?_⟩
      simp only [hpcf]
      rw [treeOK_get hFT hfL', List.getD_eq_getElem _ _ hfL', show perF[f].rows = V[f] from hrows]
    exfalso
    rw [if_neg k0] at hcheck
    by_cases k1 : pc.kind = 1
    · rw [if_pos k1] at hcheck
      exact incons_sound (wf_comb j _ _) hcheck hn hcomb
    rw [if_neg k1] at hcheck
    by_cases k2 : pc.kind = 2
    · rw [if_pos k2] at hcheck
      exact farkas_sound' (by omega) (wf_comb j _ _) hcheck hp hcomb
    rw [if_neg k2] at hcheck
    by_cases k3 : pc.kind = 3
    · rw [if_pos k3] at hcheck
      exact hH (sub_sound (wf_comb j _ _) hcheck hcomb)
    rw [if_neg k3] at hcheck
    by_cases k4 : pc.kind = 4
    · rw [if_pos k4] at hcheck
      have hw : Wf (3 + 1) (hullOf ka ++ hullOf kf) := by
        intro r hr
        rcases List.mem_append.mp hr with h | h
        · exact hwhA r h
        · exact hwhF r h
      exact incons_sound hw hcheck hn (onFlat_append_iff.mpr ⟨hoA, hoF⟩)
    rw [if_neg k4] at hcheck
    simp only [Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne, ne_eq] at hcheck
    obtain ⟨⟨pa, pf⟩, hne⟩ := hcheck
    have pf' : kf.pt = true := pf
    have pa' : ka.pt = true := pa
    clear pf pa
    have pf := pf'
    have pa := pa'
    exact hne (keyCode_eq pa pf (kA1.resolve_left (by simp [pa])).1 (kF1.resolve_left (by simp [pf])).1 hn hoA hoF)
  · rintro ⟨Gf, hG, hon⟩
    unfold stepOut at hG
    obtain ⟨x, hx, hG⟩ := List.mem_flatMap.mp hG
    obtain ⟨pc, hpc, rfl⟩ := List.mem_map.mp hG
    obtain ⟨hpc, hk⟩ := List.mem_filter.mp hpc
    simp only [beq_iff_eq] at hk
    have hxa := ha x hx
    unfold aOK at hxa
    simp only [Bool.and_eq_true, List.all_eq_true, beq_iff_eq] at hxa
    have hcheck := hxa.2 pc hpc
    unfold checkPairC at hcheck
    simp only [hk, if_true, decide_eq_true_eq] at hcheck
    have hwA : Wf (2 * j - 2) x.1 := fun r hr => by have := hxa.1.1.1.1.2 r hr; simpa using this
    have hfV : pc.f < V.length := hlV ▸ hcheck
    have hxf := hfs _ (zipIdx_zip_mem hfV hcheck)
    unfold fOK at hxf
    simp only [Bool.and_eq_true, List.all_eq_true, beq_iff_eq] at hxf
    obtain ⟨⟨⟨-, hwF⟩, hrows⟩, -⟩ := hxf
    rw [treeOK_get hFT hcheck, List.getD_eq_getElem _ _ hcheck, show perF[pc.f].rows = V[pc.f] from hrows] at hon
    obtain ⟨h1, h2⟩ := (onFlat_comb hj hwA (fun r hr => by have := hwF r hr; simpa using this)).mp hon
    exact ⟨⟨x.1, (List.of_mem_zip hx).1, h1⟩, ⟨V[pc.f], List.getElem_mem _, h2⟩⟩

end PolygonLines.FL
