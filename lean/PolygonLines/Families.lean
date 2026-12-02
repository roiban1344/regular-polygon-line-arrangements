import PolygonLines.Conj
import PolygonLines.FamData

/-!
# The solutions of `∑_{r=1}^{6} cos (π α_r) = 0` in rational numbers

`cos_sum_eq_zero_iff`: for rational `α_1, …, α_6`, the sum `∑ cos (π α_r)` vanishes if and only if
the multiset of the six values `cos (π α_r)` is that of a member of one of the 118 families of
`families` (Paper I, Section 4).

A family `(K, J)` has the constants `α = k / 2310`, `k ∈ K`, and for each `j ∈ J` a parameter `y`
with the values `α = y + 2 e / 2310`, `e ∈ PB4[j]`. Here `PB4` lists `R_2`, `R_3`, `R_5` and
`(R_5 : R_3)` with exponents with respect to a primitive 2310th root of unity.

The proof of `⇒`. The twelve roots `e ^ (± i π α_r)` form a relation `S` stable under conjugation.
By Lemma 4 (`conj_decomp`) it is a sum of minimal relations stable under conjugation, which are in
`SC62` (`selfconj_enum`), and of pairs `T + conj T` with `T` a rotation `e ^ (i θ) T₀`, `T₀ ∈ PB4`
(`small_relation`). Taking real parts, each pair gives the values of one parameter block with
`y = θ / π`, and the relations from `SC62` give the constants. The kernel checks that every such
combination gives a family of the list (`famCheck`).

The proof of `⇐`. The constants of each family, together with their conjugates, form a relation, and
so do the blocks `PB4[j]` (`vanCheck`, certificates in `FamData`).
-/

namespace PolygonLines

open Finset Complex

local notation "cj" => starRingEnd ℂ

/-! ### The families -/

/-- `cos (π k / 2310)`, the value of a constant `k` of a family. -/
noncomputable def kval (k : ℕ) : ℝ := Real.cos (Real.pi * k / 2310)

/-- The values `cos (π (y + 2 e / 2310))`, `e ∈ PB4[j]`, of a parameter block. -/
noncomputable def blockVals (j : ℕ) (y : ℝ) : Multiset ℝ :=
  ((PB4.getD j [] : List ℕ) : Multiset ℕ).map
    (fun e : ℕ => Real.cos (Real.pi * (y + 2 * (e : ℝ) / 2310)))

/-- The six values `cos (π α)` of the member of the family `F` with parameters `Q`: a pair `(j, y)`
for each parameter block `j` of `F`. -/
noncomputable def famVals (F : List ℕ × List ℕ) (Q : List (ℕ × ℝ)) : Multiset ℝ :=
  (F.1 : Multiset ℕ).map kval + (Q.map (fun q => blockVals q.1 q.2)).sum

/-- `C` is the multiset of the values `cos (π α)` of a member of the family `F`. -/
def InFamily (F : List ℕ × List ℕ) (C : Multiset ℝ) : Prop :=
  ∃ Q : List (ℕ × ℝ), (Q.map Prod.fst).Perm F.2 ∧ C = famVals F Q

/-! ### Certificates -/

lemma mem_seqs (w : List (ℕ × ℕ)) (wt : ℕ → ℕ) : ∀ (l : List ℕ) (n W : ℕ),
    (∀ i ∈ l, (i, wt i) ∈ w ∧ 1 ≤ wt i) → (l.map wt).sum = W → W ≤ n → l ∈ seqs w n W
  | [], n, W, _, hW, _ => by
    simp only [List.map_nil, List.sum_nil] at hW
    subst hW
    cases n <;> simp [seqs]
  | i :: l, n, W, h, hW, hn => by
    obtain ⟨hiw, hi1⟩ := h i List.mem_cons_self
    simp only [List.map_cons, List.sum_cons] at hW
    obtain ⟨n, rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
    obtain ⟨W, rfl⟩ : ∃ W', W = W' + 1 := ⟨W - 1, by omega⟩
    simp only [seqs, List.mem_flatMap]
    refine ⟨(i, wt i), hiw, ?_⟩
    simp only [show 1 ≤ wt i ∧ wt i ≤ W + 1 from ⟨hi1, by omega⟩, and_self, ↓reduceIte]
    exact List.mem_map.mpr ⟨l, mem_seqs w wt l n _ (fun j hj => h j (List.mem_cons_of_mem _ hj))
      (by omega) (by omega), rfl⟩

lemma sum_expandR {M : ℕ} {η : ℂ} (hη : IsPrimitiveRoot η M) (hM0 : 0 < M)
    (hM : ∀ p ∈ [2, 3, 5, 7, 11], p ∣ M) {q : ℕ × ℕ} (hq : q.1 ∈ [2, 3, 5, 7, 11]) :
    ((expandR M q).map (η ^ ·)).sum = 0 := by
  obtain ⟨p, r⟩ := q
  simp only at hq
  have hp1 : 1 < p := by simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; omega
  have hpr : IsPrimitiveRoot (η ^ (M / p)) p :=
    hη.pow hM0 (Nat.div_mul_cancel (hM p hq)).symm
  have hsum := hpr.geom_sum_eq_zero hp1
  unfold expandR
  rw [List.map_map]
  have : ((List.range p).map ((η ^ ·) ∘ fun j => (r + j * (M / p)) % M)).sum =
      η ^ r * ∑ j ∈ range p, (η ^ (M / p)) ^ j := by
    rw [mul_sum, Finset.sum, Finset.range_val, Multiset.range, Multiset.map_coe,
      Multiset.sum_coe]
    congr 1
    refine List.map_congr_left (fun j _ => ?_)
    simp only [Function.comp_apply]
    rw [pow_mod_of_pow_eq_one hη.pow_eq_one, pow_add, ← pow_mul, mul_comm (M / p) j]
  rw [this, hsum, mul_zero]

lemma sum_flatMap_expandR {M : ℕ} {η : ℂ} (hη : IsPrimitiveRoot η M) (hM0 : 0 < M)
    (hM : ∀ p ∈ [2, 3, 5, 7, 11], p ∣ M) :
    ∀ l : List (ℕ × ℕ), (∀ q ∈ l, q.1 ∈ [2, 3, 5, 7, 11]) →
      ((l.flatMap (expandR M)).map (η ^ ·)).sum = 0
  | [], _ => by simp
  | q :: l, h => by
    rw [List.flatMap_cons, List.map_append, List.sum_append,
      sum_expandR hη hM0 hM (h q List.mem_cons_self),
      sum_flatMap_expandR hη hM0 hM l (fun q' hq' => h q' (List.mem_cons_of_mem _ hq')), add_zero]

lemma vanCheck_spec {M : ℕ} {η : ℂ} (hη : IsPrimitiveRoot η M) (hM0 : 0 < M)
    (hM : ∀ p ∈ [2, 3, 5, 7, 11], p ∣ M) {E : List ℕ} {pos neg : List (ℕ × ℕ)}
    (h : vanCheck M E pos neg = true) : (E.map (η ^ ·)).sum = 0 := by
  simp only [vanCheck, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨hpr, hperm⟩ := h
  have hpr' : ∀ q ∈ pos ++ neg, q.1 ∈ [2, 3, 5, 7, 11] :=
    fun q hq => List.contains_iff_mem.mp (hpr q hq)
  have := ((List.isPerm_iff.mp hperm).map (η ^ ·)).sum_eq
  rw [List.map_append, List.sum_append,
    sum_flatMap_expandR hη hM0 hM neg (fun q hq => hpr' q (List.mem_append_right _ hq)),
    sum_flatMap_expandR hη hM0 hM pos (fun q hq => hpr' q (List.mem_append_left _ hq)),
    add_zero] at this
  exact this

lemma famVan_spec : ∀ (Fs : List (List ℕ × List ℕ)) (cs : List (List (ℕ × ℕ) × List (ℕ × ℕ))),
    famVanCheck Fs cs = true → ∀ F ∈ Fs, (∀ k ∈ F.1, k ≤ 2310) ∧
      ∃ c : List (ℕ × ℕ) × List (ℕ × ℕ), vanCheck 4620 (F.1 ++ negL 4620 F.1) c.1 c.2 = true
  | [], [], _ => by simp
  | F :: Fs, c :: cs, h => by
    simp only [famVanCheck, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h
    intro F' hF'
    rcases List.mem_cons.mp hF' with rfl | hF'
    · exact ⟨h.1.1, c, h.1.2⟩
    · exact famVan_spec Fs cs h.2 F' hF'
  | [], _ :: _, h => by simp [famVanCheck] at h
  | _ :: _, [], h => by simp [famVanCheck] at h

/-! ### Roots of unity and cosines -/

lemma re_list_sum (l : List ℂ) : l.sum.re = (l.map Complex.re).sum := by
  induction l with
  | nil => simp
  | cons a l ih => simp [ih]

/-- The primitive 4620th root `e ^ (2 π i / 4620)`. -/
noncomputable def η₀ : ℂ := Complex.exp (2 * Real.pi * I / 4620)

lemma isPrimitiveRoot_η₀ : IsPrimitiveRoot η₀ 4620 := Complex.isPrimitiveRoot_exp 4620 (by norm_num)

lemma η₀_pow (k : ℕ) : η₀ ^ k = Complex.exp (↑(Real.pi * k / 2310) * I) := by
  rw [η₀, ← Complex.exp_nat_mul]
  congr 1
  push_cast
  ring

lemma re_η₀_pow (k : ℕ) : (η₀ ^ k).re = kval k := by
  rw [η₀_pow, Complex.exp_ofReal_mul_I_re, kval]

lemma re_block (θ : ℝ) (e : ℕ) :
    (Complex.exp (θ * I) * (η₀ ^ 2) ^ e).re = Real.cos (Real.pi * (θ / Real.pi + 2 * e / 2310)) := by
  rw [← pow_mul, η₀_pow, ← Complex.exp_add, ← add_mul, ← Complex.ofReal_add,
    Complex.exp_ofReal_mul_I_re]
  congr 1
  field_simp
  push_cast
  ring

lemma map_finset_sum' {ι α β : Type*} (s : Finset ι) (M : ι → Multiset α) (g : α → β) :
    (∑ b ∈ s, M b).map g = ∑ b ∈ s, (M b).map g := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [sum_insert ha, sum_insert ha, Multiset.map_add, ih]

lemma sum_singleton_eq_map {ι α : Type*} (s : Finset ι) (c : ι → α) :
    ∑ r ∈ s, ({c r} : Multiset α) = s.val.map c := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [sum_insert ha, ih, Finset.insert_val_of_notMem ha, Multiset.map_cons, Multiset.singleton_add]

lemma le_list_sum {l : List (Multiset ℂ)} {B : Multiset ℂ} (h : B ∈ l) : B ≤ l.sum := by
  induction l with
  | nil => simp at h
  | cons a l ih =>
    rw [List.sum_cons]
    rcases List.mem_cons.mp h with rfl | h
    · exact Multiset.le_add_right _ _
    · exact (ih h).trans (Multiset.le_add_left _ _)

lemma nsmul_two_cancel {α : Type*} {a b : Multiset α} (h : 2 • a = 2 • b) : a = b := by
  classical
  ext x
  have := congrArg (Multiset.count x) h
  rw [Multiset.count_nsmul, Multiset.count_nsmul] at this
  omega

lemma count_toC {η : ℂ} (hη : IsPrimitiveRoot η 4620) {E : List ℕ} (hE : ∀ e ∈ E, e < 4620)
    {c : ℕ} (hc : c < 4620) : Multiset.count (η ^ c) (toC 1 η E) = E.count c := by
  classical
  unfold toC
  rw [Multiset.count_map, ← Multiset.coe_count, Multiset.count_eq_card_filter_eq]
  congr 1
  refine Multiset.filter_congr (fun e he => ?_)
  rw [one_mul]
  exact ⟨fun h => (hη.pow_inj hc (hE e (Multiset.mem_coe.mp he)) h), fun h => h ▸ rfl⟩

lemma mem_half_le {E : List ℕ} {e : ℕ} (he : e ∈ half E) : e ≤ 2310 := by
  simp only [half, List.mem_append, List.mem_filter, Bool.and_eq_true, decide_eq_true_eq,
    List.mem_replicate] at he
  omega

/-! ### The theorem -/

/-- `⇐`: every member of a family is a solution. -/
theorem cos_sum_of_family {F : List ℕ × List ℕ} (hF : F ∈ families) (Q : List (ℕ × ℝ)) :
    (famVals F Q).sum = 0 := by
  have hη := isPrimitiveRoot_η₀
  have hdvd : ∀ p ∈ [2, 3, 5, 7, 11], p ∣ 4620 := by decide
  -- the constants
  obtain ⟨hK, c, hc⟩ := famVan_spec _ _ famVan_ok F hF
  have h1 := vanCheck_spec hη (by norm_num) hdvd hc
  have hK0 : ((F.1 : Multiset ℕ).map kval).sum = 0 := by
    have := congrArg Complex.re h1
    rw [List.map_append, List.sum_append, Complex.add_re, Complex.zero_re] at this
    have h2 : ((negL 4620 F.1).map (η₀ ^ ·)).sum.re = ((F.1.map (η₀ ^ ·)).sum).re := by
      rw [negL, List.map_map, re_list_sum, re_list_sum, List.map_map,
        List.map_map]
      congr 1
      refine List.map_congr_left (fun k hk => ?_)
      simp only [Function.comp_apply]
      rw [← conj_eta_pow hη ((hK k hk).trans (by norm_num)), Complex.conj_re]
    rw [h2, re_list_sum, List.map_map] at this
    have h3 : (F.1.map (Complex.re ∘ (η₀ ^ ·))) = F.1.map kval :=
      List.map_congr_left (fun k _ => re_η₀_pow k)
    rw [h3] at this
    rw [Multiset.map_coe, Multiset.sum_coe]
    linarith
  -- the parameter blocks
  have hω : IsPrimitiveRoot (η₀ ^ 2) 2310 := hη.pow (by norm_num) (by norm_num)
  have hblock : ∀ j y, (blockVals j y).sum = 0 := by
    intro j y
    by_cases hj : j < 4
    · have hv := List.all_eq_true.mp pbVan_ok j (List.mem_range.mpr hj)
      have h0 := vanCheck_spec hω (by norm_num) (by decide) hv
      have : (blockVals j y).sum =
          (Complex.exp (↑(Real.pi * y) * I) * ((PB4.getD j []).map ((η₀ ^ 2) ^ ·)).sum).re := by
        rw [← List.sum_map_mul_left, re_list_sum, blockVals, Multiset.map_coe,
          Multiset.sum_coe, List.map_map]
        congr 1
        refine List.map_congr_left (fun e _ => ?_)
        simp only [Function.comp_apply]
        rw [re_block, mul_div_cancel_left₀ y Real.pi_ne_zero]
      rw [this, h0, mul_zero, Complex.zero_re]
    · have : PB4.getD j [] = [] := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by simp [PB4]; omega)]
        rfl
      rw [blockVals, this]
      simp
  rw [famVals, Multiset.sum_add, hK0, zero_add]
  induction Q with
  | nil => simp
  | cons q Q ih => rw [List.map_cons, List.sum_cons, Multiset.sum_add, hblock, ih, add_zero]

/-- The real parts of the pairs `T + conj T` are the values of the parameter blocks, twice. -/
lemma map_re_pairs (jT : Multiset ℂ → ℕ) (θT : Multiset ℂ → ℝ) : ∀ P : List (Multiset ℂ),
    (∀ T ∈ P, T = toC (Complex.exp (θT T * I)) (η₀ ^ 2) (PB4.getD (jT T) [])) →
    ((P.map (fun T : Multiset ℂ => T + T.map cj)).sum).map Complex.re =
      2 • ((P.map (fun T : Multiset ℂ => (jT T, θT T / Real.pi))).map (fun q => blockVals q.1 q.2)).sum
  | [], _ => by simp
  | T :: P, h => by
    rw [List.map_cons, List.sum_cons, Multiset.map_add, map_re_pairs jT θT P
      (fun T' hT' => h T' (List.mem_cons_of_mem _ hT')), List.map_cons, List.map_cons,
      List.sum_cons, nsmul_add]
    congr 1
    have hT : T.map Complex.re = blockVals (jT T) (θT T / Real.pi) := by
      conv_lhs => rw [h T List.mem_cons_self]
      rw [blockVals, toC, Multiset.map_map]
      exact Multiset.map_congr rfl (fun e _ => by simp only [Function.comp_apply, re_block])
    rw [Multiset.map_add, Multiset.map_map, two_nsmul, ← hT]
    congr 1

/-- `⇒`: every solution in rational numbers is a member of a family. -/
theorem family_of_cos_sum (α : Fin 6 → ℚ) (h : ∑ r, Real.cos (Real.pi * α r) = 0) :
    ∃ F ∈ families, InFamily F (univ.val.map fun r => Real.cos (Real.pi * α r)) := by
  classical
  have hη := isPrimitiveRoot_η₀
  set z : Fin 6 → ℂ := fun r => Complex.exp (↑(Real.pi * α r) * I) with hz
  set S : Multiset ℂ := ∑ r, ({z r} + {cj (z r)}) with hSdef
  -- `S` is a relation of weight 12 among roots of unity, stable under conjugation
  have hzroot : ∀ r, ∃ m, 0 < m ∧ z r ^ m = 1 := by
    intro r
    refine ⟨2 * (α r).den, by positivity, ?_⟩
    simp only [hz]
    rw [← Complex.exp_nat_mul]
    have hd : ((α r).den : ℂ) ≠ 0 := by exact_mod_cast (α r).den_nz
    have hq : ((α r : ℚ) : ℂ) = ((α r).num : ℂ) / ((α r).den : ℂ) := Rat.cast_def (α r)
    have : ((2 * (α r).den : ℕ) : ℂ) * (↑(Real.pi * α r) * I) =
        (α r).num * (2 * Real.pi * I) := by
      push_cast
      rw [hq]
      field_simp
    rw [this, Complex.exp_int_mul_two_pi_mul_I]
  have hmemS : ∀ x ∈ S, ∃ r, x = z r ∨ x = cj (z r) := by
    intro x hx
    rw [hSdef, Multiset.mem_sum] at hx
    obtain ⟨r, -, hr⟩ := hx
    simp only [Multiset.mem_add, Multiset.mem_singleton] at hr
    exact ⟨r, hr⟩
  have hSroot : ∀ x ∈ S, ∃ m, 0 < m ∧ x ^ m = 1 := by
    intro x hx
    obtain ⟨r, rfl | rfl⟩ := hmemS x hx
    · exact hzroot r
    · obtain ⟨m, hm, h⟩ := hzroot r
      exact ⟨m, hm, by rw [← map_pow, h, map_one]⟩
  have hScard : Multiset.card S = 12 := by
    rw [hSdef, Multiset.card_sum]
    simp
  have hSconj : S.map cj = S := by
    rw [hSdef, map_finset_sum']
    refine sum_congr rfl (fun r _ => ?_)
    rw [Multiset.map_add, Multiset.map_singleton, Multiset.map_singleton, Complex.conj_conj,
      add_comm]
  have hre : ∀ r, (z r).re = Real.cos (Real.pi * α r) := fun r => Complex.exp_ofReal_mul_I_re _
  have hSsum : S.sum = 0 := by
    rw [hSdef, sum_of_sum]
    have : ∀ r, ({z r} + {cj (z r)} : Multiset ℂ).sum = ((2 * Real.cos (Real.pi * α r) : ℝ) : ℂ) := by
      intro r
      rw [Multiset.sum_add, Multiset.sum_singleton, Multiset.sum_singleton, Complex.add_conj, hre]
    simp_rw [this]
    rw [← Complex.ofReal_sum, ← Finset.mul_sum, h, mul_zero, Complex.ofReal_zero]
  -- Lemma 4
  obtain ⟨A, P, hdec, hA, hP⟩ := conj_decomp hη 12 S hScard le_rfl hSsum hSconj hSroot
  have hAS : A.sum ≤ S := by rw [hdec]; exact Multiset.le_add_right _ _
  have hPS : (P.map (fun T : Multiset ℂ => T + T.map cj)).sum ≤ S := by rw [hdec]; exact Multiset.le_add_left _ _
  -- the relations stable under conjugation are in `SC62`
  have hAi : ∀ B ∈ A, ∃ i, i < 62 ∧ B = toC 1 η₀ (SC62.getD i []) := by
    intro B hB
    have hBS : B ≤ S := (le_list_sum hB).trans hAS
    obtain ⟨E, hE, hBE⟩ := selfconj_enum hη (hA B hB).1
      (fun x hx => hSroot x (Multiset.mem_of_le hBS hx))
      ((Multiset.card_le_card hBS).trans hScard.le) (hA B hB).2
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hE
    refine ⟨i, SC62_length ▸ hi, ?_⟩
    rw [hBE, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
  choose! fA hfA62 hfA using hAi
  -- the pairs are rotations of relations in `PB4`
  have hPi : ∀ T ∈ P, ∃ j, j < 4 ∧ ∃ θ : ℝ,
      T = toC (Complex.exp (θ * I)) (η₀ ^ 2) (PB4.getD j []) := by
    intro T hT
    have hTT : T + T.map cj ≤ S := (le_list_sum
      (List.mem_map_of_mem (f := fun T : Multiset ℂ => T + T.map cj) hT)).trans hPS
    have hTS : T ≤ S := (Multiset.le_add_right _ _).trans hTT
    have hc6 : Multiset.card T ≤ 6 := by
      have := Multiset.card_le_card hTT
      rw [Multiset.card_add, Multiset.card_map] at this
      omega
    obtain ⟨R, hR, u, hu, rfl⟩ := small_relation hη (hP T hT)
      (fun x hx => hSroot x (Multiset.mem_of_le hTS hx)) hc6
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hR
    refine ⟨j, by simpa [PB4] using hj, Complex.arg u, ?_⟩
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj, Option.getD_some]
    have := Complex.norm_mul_exp_arg_mul_I u
    rw [hu, Complex.ofReal_one, one_mul] at this
    rw [this]
  choose! jT hjT4 θT hθT using hPi
  -- the exponents of the relations stable under conjugation
  set iA := A.map fA with hiA
  set jP := P.map jT with hjP
  set E := iA.flatMap (fun i => SC62.getD i []) with hE
  have hAE : A.sum = toC 1 η₀ E := by
    have key : ∀ A' : List (Multiset ℂ), (∀ B ∈ A', B = toC 1 η₀ (SC62.getD (fA B) [])) →
        A'.sum = toC 1 η₀ ((A'.map fA).flatMap (fun i => SC62.getD i [])) := by
      intro A' hA'
      induction A' with
      | nil => simp [toC]
      | cons B A' ih =>
        rw [List.sum_cons, List.map_cons, List.flatMap_cons, toC_append,
          ← hA' B List.mem_cons_self, ih (fun B' hB' => hA' B' (List.mem_cons_of_mem _ hB'))]
    exact key A hfA
  have hSCb : ∀ i, ∀ e ∈ SC62.getD i [], e < 4620 := by
    intro i e he
    rw [List.getD_eq_getElem?_getD] at he
    cases hi : SC62[i]? with
    | none => simp [hi] at he
    | some E' =>
      rw [hi, Option.getD_some] at he
      have := List.all_eq_true.mp SC62_bound E' (List.mem_of_getElem? hi)
      exact of_decide_eq_true (List.all_eq_true.mp this e he)
  have hEb : ∀ e ∈ E, e < 4620 := by
    intro e he
    obtain ⟨i, -, he⟩ := List.mem_flatMap.mp he
    exact hSCb i e he
  -- weights
  set wt : ℕ → ℕ := fun i => (SC62.getD i []).length with hwt
  set wtP : ℕ → ℕ := fun j => (PB4.getD j []).length with hwtP
  have hWA : Multiset.card A.sum = (iA.map wt).sum := by
    rw [hAE, card_toC, hE, List.length_flatMap]
  have hWP : Multiset.card (P.map (fun T : Multiset ℂ => T + T.map cj)).sum = 2 * (jP.map wtP).sum := by
    have key : ∀ P' : List (Multiset ℂ), (∀ T ∈ P',
        T = toC (Complex.exp (θT T * I)) (η₀ ^ 2) (PB4.getD (jT T) [])) →
        Multiset.card (P'.map (fun T : Multiset ℂ => T + T.map cj)).sum = 2 * ((P'.map jT).map wtP).sum := by
      intro P' hP'
      induction P' with
      | nil => simp
      | cons T P' ih =>
        have hcT : Multiset.card T = wtP (jT T) := by
          conv_lhs => rw [hP' T List.mem_cons_self]
          rw [card_toC]
        rw [List.map_cons, List.sum_cons, Multiset.card_add, Multiset.card_add, Multiset.card_map,
          ih (fun T' hT' => hP' T' (List.mem_cons_of_mem _ hT')), List.map_cons, List.map_cons,
          List.sum_cons, hcT]
        ring
    exact key P hθT
  have h12 : (iA.map wt).sum + 2 * (jP.map wtP).sum = 12 := by
    rw [← hWA, ← hWP, ← Multiset.card_add, ← hdec, hScard]
  have hiAseq : iA ∈ seqs wSC (iA.map wt).sum (iA.map wt).sum := by
    refine mem_seqs wSC wt iA _ _ (fun i hi => ?_) rfl le_rfl
    obtain ⟨B, hB, rfl⟩ := List.mem_map.mp hi
    refine ⟨by rw [wSC_eq]; exact List.mem_map.mpr ⟨fA B, List.mem_range.mpr (hfA62 B hB), rfl⟩, ?_⟩
    have := Multiset.card_pos.mpr (hA B hB).1.1
    rwa [hfA B hB, card_toC] at this
  have hjPseq : jP ∈ seqs wPB (jP.map wtP).sum (jP.map wtP).sum := by
    refine mem_seqs wPB wtP jP _ _ (fun j hj => ?_) rfl le_rfl
    obtain ⟨T, hT, rfl⟩ := List.mem_map.mp hj
    refine ⟨by rw [wPB_eq]; exact List.mem_map.mpr ⟨jT T, List.mem_range.mpr (hjT4 T hT), rfl⟩, ?_⟩
    have := Multiset.card_pos.mpr (hP T hT).1
    rwa [hθT T hT, card_toC] at this
  -- `1` and `-1` occur an even number of times in `E`
  have hcountS : ∀ x : ℂ, cj x = x → Even (Multiset.count x S) := by
    intro x hx
    rw [hSdef, Multiset.count_sum']
    refine Finset.even_sum _ (fun r _ => ?_)
    rw [Multiset.count_add, Multiset.count_singleton, Multiset.count_singleton]
    have hiff : x = cj (z r) ↔ x = z r := by
      constructor
      · intro h'
        rw [← hx, h', Complex.conj_conj]
      · intro h'
        rw [← hx, h']
    by_cases h' : x = z r
    · have h2 : z r = cj (z r) := h' ▸ hiff.mpr h'
      simp only [h', ← h2, ↓reduceIte]
      exact ⟨1, rfl⟩
    · simp only [h', mt hiff.mp h', ↓reduceIte]
      exact ⟨0, rfl⟩
  have hcountP : ∀ x : ℂ, cj x = x → ∀ P' : List (Multiset ℂ),
      Even (Multiset.count x (P'.map (fun T : Multiset ℂ => T + T.map cj)).sum) := by
    intro x hx P'
    induction P' with
    | nil => simp
    | cons T P' ih =>
      rw [List.map_cons, List.sum_cons, Multiset.count_add, Multiset.count_add]
      have : Multiset.count x (T.map cj) = Multiset.count x T := by
        conv_lhs => rw [← hx]
        exact Multiset.count_map_eq_count' _ _ (starRingEnd ℂ).injective _
      rw [this, ← two_mul]
      exact (even_two_mul _).add ih
  have hcountE : ∀ c : ℕ, c < 4620 → cj (η₀ ^ c) = η₀ ^ c → Even (E.count c) := by
    intro c hc hcj
    rw [← count_toC hη hEb hc, ← hAE]
    have h1 := hcountS _ hcj
    rw [hdec, Multiset.count_add] at h1
    exact (Nat.even_add.mp h1).mpr (hcountP _ hcj P)
  have hneg1 : η₀ ^ 2310 = -1 :=
    (hη.pow (by norm_num) (show 4620 = 2310 * 2 by norm_num)).eq_neg_one_of_two_right
  have hpar0 := Nat.even_iff.mp (hcountE 0 (by norm_num) (by simp))
  have hpar1 := Nat.even_iff.mp (hcountE 2310 (by norm_num) (by rw [hneg1]; simp))
  -- the check
  have hfc : famCheck families (iA.map wt).sum = true := by
    have hall : ∀ W ∈ [0, 2, 4, 6, 8, 10, 12], famCheck families W = true := by
      simp [famCheck0, famCheck2, famCheck4, famCheck6, famCheck8, famCheck10, famCheck12]
    exact hall _ (by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega)
  simp only [famCheck, List.all_eq_true] at hfc
  have hc := hfc iA hiAseq
  rw [← hE, hpar0, hpar1, show (12 - (iA.map wt).sum) / 2 = (jP.map wtP).sum by omega] at hc
  simp only [beq_self_eq_true, Bool.and_self, Bool.not_true, Bool.false_or, Bool.and_eq_true,
    List.all_eq_true] at hc
  obtain ⟨hperm, hfam⟩ := hc
  have hF := List.contains_iff_mem.mp (hfam jP hjPseq)
  refine ⟨_, hF, P.map (fun T => (jT T, θT T / Real.pi)), ?_, ?_⟩
  · rw [List.map_map]
    exact (isort_perm jP).symm
  -- the values
  apply nsmul_two_cancel
  set K := half E with hK
  have hKb : ∀ k ∈ K, k < 4620 := fun k hk => (mem_half_le hk).trans_lt (by norm_num)
  have h1 : S.map Complex.re = 2 • univ.val.map (fun r => Real.cos (Real.pi * α r)) := by
    rw [hSdef, map_finset_sum', ← sum_singleton_eq_map, Finset.smul_sum]
    refine sum_congr rfl (fun r _ => ?_)
    rw [Multiset.map_add, Multiset.map_singleton, Multiset.map_singleton, Complex.conj_re, hre,
      two_nsmul]
  have h2 : (A.sum).map Complex.re = 2 • (K : Multiset ℕ).map kval := by
    rw [hAE, toC_perm (List.isPerm_iff.mp hperm), toC_append, Multiset.map_add,
      ← map_conj_toC hη hKb, Multiset.map_map, two_nsmul]
    have : (Complex.re ∘ cj) = Complex.re := funext (fun x => Complex.conj_re x)
    rw [this]
    have h3 : (toC 1 η₀ K).map Complex.re = (K : Multiset ℕ).map kval := by
      rw [toC, Multiset.map_map]
      exact Multiset.map_congr rfl (fun k _ => by simp [re_η₀_pow])
    rw [h3]
  rw [← h1, hdec, Multiset.map_add, h2, map_re_pairs jT θT P hθT, famVals, nsmul_add]
  congr 2
  exact congrArg (Multiset.map kval) (Multiset.coe_eq_coe.mpr (isort_perm K)).symm

/-- **The rational solutions of `∑_{r=1}^{6} cos (π α_r) = 0`** (Paper I, Section 4): the sum
vanishes if and only if the six values `cos (π α_r)` are those of a member of one of the 118
families. -/
theorem cos_sum_eq_zero_iff (α : Fin 6 → ℚ) :
    ∑ r, Real.cos (Real.pi * α r) = 0 ↔
      ∃ F ∈ families, InFamily F (univ.val.map fun r => Real.cos (Real.pi * α r)) := by
  refine ⟨family_of_cos_sum α, ?_⟩
  rintro ⟨F, hF, Q, -, hQ⟩
  rw [Finset.sum_eq_multiset_sum, hQ]
  exact cos_sum_of_family hF Q

end PolygonLines
