import PolygonLines.Flat

/-!
# Parametrizing the lattice points of a flat

A flat `R` (rows of length `d + 1`) of dimension `k` is given with a rational point `r = rn / rd`,
integer directions `W₁, …, W_k` and dual integer vectors `a₁, …, a_k` (`aᵢ · Wⱼ = δᵢⱼ`, `aᵢ · rn = 0`),
and a certificate that the directions span the solutions: `L (v - Σ (aᵢ · v) Wᵢ) = M (R v)`
(`checkParam`). Then the integer points `p` on `R` at the scale `n` are `p = (n / rd) rn + Σ κᵢ Wᵢ`
with `κᵢ = aᵢ · p` (`param_of_onFlat`, `onFlat_param`), and there are none unless `rd ∣ n`
(`rd_dvd_of_onFlat`).
-/

namespace PolygonLines.FL

open Finset

/-- A vector of length `d` from a list. -/
def vecOf (d : ℕ) (l : List ℤ) : Fin d → ℤ := fun i => l.getD i 0

/-- `Σ_{i<k} κᵢ Wᵢ` (vectors of length `d`). -/
def lin (d : ℕ) : List ℤ → List (List ℤ) → List ℤ := combo d

/-- The checks of a parametrization of the flat `R` of dimension `k = dirs.length`. -/
def checkParam (d : ℕ) (R : List (List ℤ)) (rn : List ℤ) (rd : ℕ) (dirs duals : List (List ℤ))
    (L : ℤ) (M : List (List ℤ)) (bez : List ℤ) (bez0 : ℤ) : Bool :=
  rd != 0 && L != 0 && rn.length == d && dirs.length == duals.length &&
  -- `gcd (rd, rn) = 1`: `bez0 rd + Σ bezₖ rnₖ = 1`
  bez0 * rd + dot bez rn == 1 &&
  dirs.all (fun w => w.length == d) && duals.all (fun a => a.length == d) &&
  R.all (fun r => r.length == d + 1) &&
  -- the point and the directions lie on / in the flat
  R.all (fun r => dot (r.take d) rn + r.getD d 0 * rd == 0) &&
  R.all (fun r => dirs.all (fun w => dot (r.take d) w == 0)) &&
  -- duality
  (List.range dirs.length).all (fun i => (List.range dirs.length).all (fun j =>
    dot (duals.getD i []) (dirs.getD j []) == if i = j then 1 else 0)) &&
  duals.all (fun a => dot a rn == 0) &&
  -- completeness: `L (eₖ - Σᵢ Wᵢ[k] aᵢ) = Σ_r M[k][r] (row r)` for every `k`
  (List.range d).all (fun k =>
    smulV L (addV ((List.range d).map (fun j => if j = k then 1 else 0))
      (smulV (-1) (combo d (dirs.map (fun w => w.getD k 0)) duals))) ==
    combo d (M.getD k []) (R.map (fun r => r.take d)))

/-! ### Entries of the vector operations -/

lemma getD_addV : ∀ (x y : List ℤ) (k : ℕ), k < x.length → k < y.length →
    (addV x y).getD k 0 = x.getD k 0 + y.getD k 0
  | a :: x, b :: y, 0, _, _ => by simp [addV]
  | a :: x, b :: y, k + 1, h1, h2 => by
    simp only [List.length_cons, Nat.add_lt_add_iff_right] at h1 h2
    have := getD_addV x y k h1 h2
    simp only [addV, List.getD_cons_succ]
    exact this
  | [], _, _, h, _ => by simp at h
  | _ :: _, [], _, _, h => by simp at h

lemma getD_smulV (c : ℤ) (x : List ℤ) (k : ℕ) : (smulV c x).getD k 0 = c * x.getD k 0 := by
  simp [smulV, List.getD_eq_getElem?_getD, List.getElem?_map]
  cases x[k]? <;> simp

lemma getD_combo (m : ℕ) {A : List (List ℤ)} (hA : ∀ r ∈ A, r.length = m) (k : ℕ) (hk : k < m) :
    ∀ (μ : List ℤ), (combo m μ A).getD k 0 =
      ∑ i ∈ range (min μ.length A.length), μ.getD i 0 * (A.getD i []).getD k 0 := by
  induction A with
  | nil => intro μ; cases μ <;> simp [combo, zeroV, List.getD_eq_getElem?_getD, List.getElem?_replicate, hk]
  | cons r A ih =>
    intro μ
    cases μ with
    | nil => simp [combo, zeroV, List.getD_eq_getElem?_getD, List.getElem?_replicate, hk]
    | cons a μ =>
      have hr : r.length = m := hA r (by simp)
      have hA' : ∀ r' ∈ A, r'.length = m := fun r' h => hA r' (by simp [h])
      simp only [combo]
      rw [getD_addV _ _ k (by simp [smulV, hr, hk]) (by rw [length_combo m hA']; exact hk),
        getD_smulV, ih hA' μ]
      simp only [List.length_cons, Nat.succ_min_succ, Finset.sum_range_succ']
      simp [List.getD_cons_succ, List.getD_cons_zero]
      ring

/-! ### The parametrization -/

section param

variable {d : ℕ} {R : List (List ℤ)} {rn : List ℤ} {rd : ℕ} {dirs duals : List (List ℤ)} {L : ℤ}
  {M : List (List ℤ)} {bez : List ℤ} {bez0 : ℤ}

/-- The facts checked by `checkParam`. -/
structure ParamOK (d : ℕ) (R : List (List ℤ)) (rn : List ℤ) (rd : ℕ) (dirs duals : List (List ℤ))
    (L : ℤ) (M : List (List ℤ)) (bez : List ℤ) (bez0 : ℤ) : Prop where
  rd0 : rd ≠ 0
  L0 : L ≠ 0
  rnl : rn.length = d
  dl : dirs.length = duals.length
  bezout : bez0 * rd + dot bez rn = 1
  dirl : ∀ w ∈ dirs, w.length = d
  dual : ∀ a ∈ duals, a.length = d
  rowl : ∀ r ∈ R, r.length = d + 1
  onR : ∀ r ∈ R, dot (r.take d) rn + r.getD d 0 * rd = 0
  dirR : ∀ r ∈ R, ∀ w ∈ dirs, dot (r.take d) w = 0
  duality : ∀ i < dirs.length, ∀ j < dirs.length, dot (duals.getD i []) (dirs.getD j []) = if i = j then 1 else 0
  dualrn : ∀ a ∈ duals, dot a rn = 0
  compl : ∀ k < d, smulV L (addV ((List.range d).map (fun j => if j = k then 1 else 0))
      (smulV (-1) (combo d (dirs.map (fun w => w.getD k 0)) duals))) =
    combo d (M.getD k []) (R.map (fun r => r.take d))

theorem paramOK_of_check (h : checkParam d R rn rd dirs duals L M bez bez0 = true) :
    ParamOK d R rn rd dirs duals L M bez bez0 := by
  simp only [checkParam, Bool.and_eq_true, bne_iff_ne, ne_eq, beq_iff_eq, List.all_eq_true,
    decide_eq_true_eq, Nat.cast_eq_zero] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩, h11⟩, h12⟩, h13⟩ := h
  refine ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, fun i hi j hj => ?_, h12, fun k hk => h13 k (List.mem_range.mpr hk)⟩
  have := h11 i (List.mem_range.mpr hi) j (List.mem_range.mpr hj)
  split_ifs at this ⊢ <;> simpa using this

lemma dot_unit (d k : ℕ) (hk : k < d) (v : List ℤ) (hv : v.length = d) :
    dot ((List.range d).map (fun j => if j = k then (1 : ℤ) else 0)) v = v.getD k 0 := by
  rw [dot_eq_sum _ _ (by simp [hv]), List.length_map, List.length_range, Finset.sum_eq_single k]
  · simp [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hk]
  · intro j hj hjk
    have := Finset.mem_range.mp hj
    simp [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range this, hjk]
  · intro h; exact absurd (Finset.mem_range.mpr hk) h

lemma zipWith_map_sum (f g : List ℤ → ℤ) : ∀ (A B : List (List ℤ)), A.length = B.length →
    (List.zipWith (fun a r => a * f r) (A.map g) B).sum =
      ∑ i ∈ range A.length, f (B.getD i []) * g (A.getD i [])
  | [], [], _ => by simp
  | a :: A, b :: B, h => by
    simp only [List.length_cons, Nat.add_right_cancel_iff] at h
    simp only [List.map_cons, List.zipWith_cons_cons, List.sum_cons, List.length_cons,
      Finset.sum_range_succ', List.getD_cons_succ, List.getD_cons_zero, zipWith_map_sum f g A B h]
    ring
  | [], _ :: _, h => by simp at h
  | _ :: _, [], h => by simp at h

/-- **Completeness**: a vector annihilated by the rows is a combination of the directions. -/
lemma compl_apply (H : ParamOK d R rn rd dirs duals L M bez bez0) (v : List ℤ) (hv : v.length = d)
    (h0 : ∀ r ∈ R, dot (r.take d) v = 0) (k : ℕ) (hk : k < d) :
    v.getD k 0 = ∑ i ∈ range dirs.length, dot (duals.getD i []) v * (dirs.getD i []).getD k 0 := by
  have e := congrArg (fun x => dot x v) (H.compl k hk)
  have hRt : ∀ r ∈ R.map (fun r => r.take d), r.length = d := by
    intro r hr; obtain ⟨r', hr', rfl⟩ := List.mem_map.mp hr; simp [H.rowl r' hr']
  have hRt0 : ∀ r ∈ R.map (fun r => r.take d), dot r v = 0 := by
    intro r hr; obtain ⟨r', hr', rfl⟩ := List.mem_map.mp hr; exact h0 r' hr'
  rw [dot_combo_zero hRt hv hRt0, dot_smulV,
    dot_addV _ _ _ (by simp [hv]) (by simp [smulV, length_combo d H.dual, hv]), dot_smulV,
    dot_unit d k hk v hv, dot_combo d v hv duals H.dual] at e
  have hL := H.L0
  have e2 : v.getD k 0 - (List.zipWith (fun a r => a * dot r v) (dirs.map (fun w => w.getD k 0)) duals).sum = 0 := by
    have := mul_eq_zero.mp e
    rcases this with h | h
    · exact absurd h hL
    · linarith
  rw [sub_eq_zero] at e2
  rw [e2, zipWith_map_sum (fun r => dot r v) (fun w => w.getD k 0) dirs duals H.dl]

lemma row_resid {d : ℕ} {r : List ℤ} (hr : r.length = d + 1) (p : Fin d → ℤ) (n : ℕ) :
    dot r (pn p n) = dot (r.take d) (List.ofFn p) + r.getD d 0 * n := by
  have e : r = r.take d ++ [r.getD d 0] := by
    apply List.ext_getElem (by simp [hr]); intro i h1 h2
    rcases Nat.lt_or_ge i d with k | k
    · simp [List.getElem_append_left (show i < (r.take d).length by simp [hr]; omega)]
    · have : i = d := by omega
      subst this
      simp [List.getElem_append_right (show (r.take i).length ≤ i by simp), List.getElem?_eq_getElem (show i < r.length by omega)]
  conv_lhs => rw [e]
  rw [pn, dot_append _ _ _ _ (by simp [hr])]
  simp [dot]

lemma ofFn_getD {d : ℕ} (p : Fin d → ℤ) {k : ℕ} (hk : k < d) : (List.ofFn p).getD k 0 = p ⟨k, hk⟩ := by
  simp [List.getD_eq_getElem?_getD, hk]

lemma dot_ofFn {d : ℕ} (x : List ℤ) (hx : x.length = d) (p : Fin d → ℤ) :
    dot x (List.ofFn p) = ∑ k : Fin d, x.getD k 0 * p k := by
  rw [dot_eq_sum _ _ (by simp [hx]), hx, Finset.sum_range (fun k => x.getD k 0 * (List.ofFn p).getD k 0)]
  apply Finset.sum_congr rfl; intro k _; rw [ofFn_getD p k.isLt]

lemma dot_comm : ∀ (x y : List ℤ), dot x y = dot y x
  | a :: x, b :: y => by simp only [dot, dot_comm x y]; ring
  | [], [] => rfl
  | [], _ :: _ => rfl
  | _ :: _, [] => rfl

lemma dot_smulV_right (c : ℤ) (x y : List ℤ) : dot x (smulV c y) = c * dot x y := by
  rw [dot_comm, dot_smulV, dot_comm]

lemma dot_addV_right (x y z : List ℤ) (hy : y.length = x.length) (hz : z.length = x.length) :
    dot x (addV y z) = dot x y + dot x z := by
  rw [dot_comm, dot_addV _ _ _ hy hz, dot_comm y, dot_comm z]

/-- **Points on the flat are parametrized.** -/
theorem param_of_onFlat (H : ParamOK d R rn rd dirs duals L M bez bez0) {n : ℕ} {p : Fin d → ℤ}
    (hon : OnFlat R n p) :
    ∀ k < d, (rd : ℤ) * (List.ofFn p).getD k 0 = n * rn.getD k 0 +
      rd * ∑ i ∈ range dirs.length, dot (duals.getD i []) (List.ofFn p) * (dirs.getD i []).getD k 0 := by
  set pl := List.ofFn p
  have hpl : pl.length = d := by simp [pl]
  set v := addV (smulV rd pl) (smulV (-(n : ℤ)) rn) with hv
  have hvl : v.length = d := by simp [hv, length_addV, smulV, hpl, H.rnl]
  have h0 : ∀ r ∈ R, dot (r.take d) v = 0 := by
    intro r hr
    have e1 := hon r hr
    rw [row_resid (H.rowl r hr)] at e1
    have e2 := H.onR r hr
    have hrt : (r.take d).length = d := by simp [H.rowl r hr]
    rw [hv, dot_addV_right _ _ _ (by simp [smulV, hpl, hrt]) (by simp [smulV, H.rnl, hrt]),
      dot_smulV_right, dot_smulV_right]
    linear_combination (rd : ℤ) * e1 - (n : ℤ) * e2
  intro k hk
  have := compl_apply H v hvl h0 k hk
  rw [hv, getD_addV _ _ k (by simp [smulV, hpl, hk]) (by simp [smulV, H.rnl, hk]), getD_smulV,
    getD_smulV] at this
  have hdual : ∀ i ∈ range dirs.length, dot (duals.getD i []) v = rd * dot (duals.getD i []) pl := by
    intro i hi
    have hi' := Finset.mem_range.mp hi
    have ha : duals.getD i [] ∈ duals := by
      rw [List.getD_eq_getElem _ _ (by rw [← H.dl]; exact hi')]; exact List.getElem_mem _
    have hal := H.dual _ ha
    rw [hv, dot_addV_right _ _ _ (by rw [smulV, List.length_map, hpl, hal])
      (by rw [smulV, List.length_map, H.rnl, hal]),
      dot_smulV_right, dot_smulV_right, H.dualrn _ ha]
    ring
  rw [Finset.sum_congr rfl (fun i hi => by rw [hdual i hi])] at this
  rw [Finset.mul_sum]
  simp only [mul_assoc] at this ⊢
  linarith

lemma dvd_dot_of {rd n : ℤ} : ∀ (bez rn : List ℤ), (∀ k < rn.length, rd ∣ n * rn.getD k 0) →
    rd ∣ n * dot bez rn
  | [], _, _ => by simp [dot]
  | _ :: _, [], _ => by simp [dot]
  | b :: bez, x :: rn, h => by
    have h0 := h 0 (by simp)
    have ih := dvd_dot_of bez rn (fun k hk => by
      have := h (k + 1) (by simp; omega); simpa using this)
    simp only [List.getD_cons_zero] at h0
    simp only [dot, mul_add]
    exact dvd_add (by rw [show n * (b * x) = b * (n * x) by ring]; exact dvd_mul_of_dvd_right h0 _) ih

/-- **Points exist only when `rd ∣ n`.** -/
theorem rd_dvd_of_onFlat (H : ParamOK d R rn rd dirs duals L M bez bez0) {n : ℕ} {p : Fin d → ℤ}
    (hon : OnFlat R n p) : (rd : ℤ) ∣ n := by
  have hp := param_of_onFlat H hon
  have h1 : ∀ k < rn.length, (rd : ℤ) ∣ n * rn.getD k 0 := by
    intro k hk
    rw [H.rnl] at hk
    exact ⟨(List.ofFn p).getD k 0 - ∑ i ∈ range dirs.length,
      dot (duals.getD i []) (List.ofFn p) * (dirs.getD i []).getD k 0, by linear_combination -(hp k hk)⟩
  have := dvd_dot_of bez rn h1
  have e : (n : ℤ) = bez0 * n * rd + n * dot bez rn := by
    have := H.bezout; linear_combination -(n : ℤ) * this
  rw [e]
  exact dvd_add (dvd_mul_left _ _) this

/-- The point of the parameters `κ` at the scale `n` (for `rd ∣ n`). -/
def plist (d : ℕ) (rn : List ℤ) (rd n : ℕ) (dirs : List (List ℤ)) (κ : List ℤ) : List ℤ :=
  addV (smulV ((n : ℤ) / rd) rn) (combo d κ dirs)

lemma plist_length (H : ParamOK d R rn rd dirs duals L M bez bez0) (n : ℕ) (κ : List ℤ) :
    (plist d rn rd n dirs κ).length = d := by
  simp [plist, length_addV, smulV, H.rnl, length_combo d H.dirl]

/-- **The points of the parameters lie on the flat.** -/
theorem onFlat_plist (H : ParamOK d R rn rd dirs duals L M bez bez0) {n : ℕ} (hd : (rd : ℤ) ∣ n)
    (κ : List ℤ) : OnFlat R n (vecOf d (plist d rn rd n dirs κ)) := by
  intro r hr
  have hl := plist_length H n κ
  have hofn : List.ofFn (vecOf d (plist d rn rd n dirs κ)) = plist d rn rd n dirs κ := by
    apply List.ext_getElem (by simp [hl]); intro i h1 h2
    simp [vecOf, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h2]
  rw [row_resid (H.rowl r hr), hofn]
  have hrt : (r.take d).length = d := by simp [H.rowl r hr]
  rw [plist, dot_addV_right _ _ _ (by rw [smulV, List.length_map, H.rnl, hrt])
    (by rw [length_combo d H.dirl, hrt]), dot_smulV_right, dot_comm _ (combo d κ dirs),
    dot_combo_zero H.dirl hrt (fun w hw => by rw [dot_comm]; exact H.dirR r hr w hw)]
  have e2 := H.onR r hr
  obtain ⟨q, hq⟩ := hd
  have hrd : (rd : ℤ) ≠ 0 := by exact_mod_cast H.rd0
  rw [hq, Int.mul_ediv_cancel_left _ hrd]
  linear_combination q * e2

lemma zipWith_sum_range (f : List ℤ → ℤ) : ∀ (κ : List ℤ) (A : List (List ℤ)), κ.length = A.length →
    (List.zipWith (fun a r => a * f r) κ A).sum = ∑ i ∈ range A.length, κ.getD i 0 * f (A.getD i [])
  | [], [], _ => by simp
  | a :: κ, b :: A, h => by
    simp only [List.length_cons, Nat.add_right_cancel_iff] at h
    simp only [List.zipWith_cons_cons, List.sum_cons, List.length_cons, Finset.sum_range_succ',
      List.getD_cons_succ, List.getD_cons_zero, zipWith_sum_range f κ A h]
    ring
  | [], _ :: _, h => by simp at h
  | _ :: _, [], h => by simp at h

/-- The parameters of a point. -/
def kappa (dirs duals : List (List ℤ)) {d : ℕ} (p : Fin d → ℤ) : List ℤ :=
  (List.range dirs.length).map (fun i => dot (duals.getD i []) (List.ofFn p))

lemma kappa_length {d : ℕ} (p : Fin d → ℤ) : (kappa dirs duals p).length = dirs.length := by simp [kappa]

lemma getD_plist (H : ParamOK d R rn rd dirs duals L M bez bez0) (n : ℕ) (κ : List ℤ) (hκ : κ.length = dirs.length)
    (k : ℕ) (hk : k < d) :
    (plist d rn rd n dirs κ).getD k 0 = (n : ℤ) / rd * rn.getD k 0 +
      ∑ i ∈ range dirs.length, κ.getD i 0 * (dirs.getD i []).getD k 0 := by
  rw [plist, getD_addV _ _ k (by simp [smulV, H.rnl, hk]) (by rw [length_combo d H.dirl]; exact hk),
    getD_smulV, getD_combo d H.dirl k hk, hκ, min_self]

/-- **The parameters of the point of the parameters.** -/
theorem kappa_plist (H : ParamOK d R rn rd dirs duals L M bez bez0) {n : ℕ} (hd : (rd : ℤ) ∣ n)
    (κ : List ℤ) (hκ : κ.length = dirs.length) :
    kappa dirs duals (vecOf d (plist d rn rd n dirs κ)) = κ := by
  have hl := plist_length H n κ
  have hofn : List.ofFn (vecOf d (plist d rn rd n dirs κ)) = plist d rn rd n dirs κ := by
    apply List.ext_getElem (by simp [hl]); intro i h1 h2
    simp [vecOf, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h2]
  apply List.ext_getElem (by simp [kappa, hκ]); intro j h1 h2
  simp only [kappa, List.getElem_map, List.getElem_range, hofn]
  have hj : j < dirs.length := by simpa [kappa] using h1
  have ha : duals.getD j [] ∈ duals := by
    rw [List.getD_eq_getElem _ _ (by rw [← H.dl]; exact hj)]; exact List.getElem_mem _
  have hal := H.dual _ ha
  rw [plist, dot_addV_right _ _ _ (by rw [smulV, List.length_map, H.rnl, hal])
    (by rw [length_combo d H.dirl, hal]), dot_smulV_right, H.dualrn _ ha, mul_zero, zero_add,
    dot_comm, dot_combo d _ hal dirs H.dirl]
  rw [zipWith_sum_range (fun r => dot r (duals.getD j [])) κ dirs hκ, Finset.sum_eq_single j]
  · rw [dot_comm, H.duality j hj j hj, if_pos rfl, mul_one, List.getD_eq_getElem _ _ (by rw [hκ]; exact hj)]
  · intro i hi hij
    rw [dot_comm, H.duality j hj i (Finset.mem_range.mp hi), if_neg (Ne.symm hij), mul_zero]
  · intro h; exact absurd (Finset.mem_range.mpr hj) h

/-- **The point of the parameters of a point.** -/
theorem plist_kappa (H : ParamOK d R rn rd dirs duals L M bez bez0) {n : ℕ} {p : Fin d → ℤ}
    (hon : OnFlat R n p) : vecOf d (plist d rn rd n dirs (kappa dirs duals p)) = p := by
  have hd := rd_dvd_of_onFlat H hon
  have hp := param_of_onFlat H hon
  funext k
  have hk := k.isLt
  simp only [vecOf]
  rw [getD_plist H n _ (kappa_length p) k hk]
  have hrd : (rd : ℤ) ≠ 0 := by exact_mod_cast H.rd0
  obtain ⟨q, hq⟩ := hd
  have e := hp k hk
  rw [ofFn_getD p hk, hq] at e
  rw [hq, Int.mul_ediv_cancel_left _ hrd]
  have e2 : ∑ i ∈ range dirs.length, (kappa dirs duals p).getD i 0 * (dirs.getD i []).getD k 0 =
      ∑ i ∈ range dirs.length, dot (duals.getD i []) (List.ofFn p) * (dirs.getD i []).getD k 0 := by
    apply Finset.sum_congr rfl; intro i hi
    simp [kappa, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range (Finset.mem_range.mp hi)]
  rw [e2]
  have : (rd : ℤ) * p k = rd * (q * rn.getD k 0 + ∑ i ∈ range dirs.length,
      dot (duals.getD i []) (List.ofFn p) * (dirs.getD i []).getD k 0) := by
    rw [mul_add, e]; ring
  exact (mul_left_cancel₀ hrd this).symm

/-- The number of points of a flat in the open simplex at the scale `n`. -/
noncomputable def E (d : ℕ) (R : List (List ℤ)) (n : ℕ) : ℕ := by
  classical
  exact ((S3.Lam d n).filter (OnFlat R n)).card

/-- **Counting the points of a flat by their parameters.** -/
theorem card_eq_of (H : ParamOK d R rn rd dirs duals L M bez bez0) {n : ℕ} (T : Finset (List ℤ))
    (hT : (rd : ℤ) ∣ n → ∀ κ, κ ∈ T ↔ κ.length = dirs.length ∧ vecOf d (plist d rn rd n dirs κ) ∈ S3.Lam d n) :
    E d R n = if (rd : ℤ) ∣ n then T.card else 0 := by
  classical
  unfold E
  split_ifs with hd
  · apply Finset.card_bij' (fun p _ => kappa dirs duals p) (fun κ _ => vecOf d (plist d rn rd n dirs κ))
    · intro p hp
      simp only [Finset.mem_filter] at hp
      rw [hT hd]
      refine ⟨kappa_length p, ?_⟩
      rw [plist_kappa H hp.2]; exact hp.1
    · intro κ hκ
      rw [hT hd] at hκ
      simp only [Finset.mem_filter]
      exact ⟨hκ.2, onFlat_plist H hd κ⟩
    · intro p hp
      simp only [Finset.mem_filter] at hp
      exact plist_kappa H hp.2
    · intro κ hκ
      rw [hT hd] at hκ
      exact kappa_plist H hd κ hκ.1
  · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro p _ hon
    exact hd (rd_dvd_of_onFlat H hon)

end param

end PolygonLines.FL
