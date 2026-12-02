import PolygonLines.Search3ConvDefs
import PolygonLines.Search3Group
import PolygonLines.Enum

/-!
# The kept leaves are pieces of the families

If a kept leaf `P` of a family `(K, J)` has a slot certificate (`convCheck`), then for every choice
of the parameters `T`, the six values `cos (π (X_r / 4620 - 1/2))` of `X_r = c_r + s_r T_{b_r}` are
those of a member of the family (`conv_sound`).
-/

namespace PolygonLines.S3

open PolygonLines

/-- The value of a slot code, for the block parameters `yb`. -/
noncomputable def slotVal (yb : ℕ → ℝ) (code : ℕ) : ℝ :=
  if code < 10000 then kval code else bval (yb (code / 10000 - 1)) (code % 10000)

/-- The block parameters of a certificate. -/
noncomputable def ybOf (c : List ℕ) (T : ℕ → ℝ) (b : ℕ) : ℝ :=
  sgn (c.getD (2 * b + 1) 0) * (T b / 4620 - 1 / 2) - 2 * (c.getD (2 * b) 0 : ℝ) / 2310

/-- The point of the leaf for the parameters `T`. -/
noncomputable def leafX (P : ℕ) (T : ℕ → ℝ) (r : ℕ) : ℝ := leafC P r + leafS P r * T (leafB P r)

lemma cos_shift {a b : ℝ} (s : ℕ) (q : ℤ) (h : a = sgn s * b + 2 * q) :
    Real.cos (Real.pi * a) = Real.cos (Real.pi * b) := by
  rw [h, cos_pi_add_two_mul, cos_pi_sgn]

lemma int_emod_eq {a : ℤ} (h : a % 9240 = 0) : ∃ q : ℤ, a = 9240 * q :=
  ⟨a / 9240, by omega⟩

theorem posOK_val {J : List ℕ} {P : ℕ} {c : List ℕ} {r : ℕ} (h : posOK J P c r = true) (T : ℕ → ℝ) :
    val (leafX P T) r = slotVal (ybOf c T) (slotCode P c r) := by
  unfold posOK at h
  unfold slotCode
  simp only [nbeq, nadd, nsub, nmul, ndiv, nmod, nble, nblt, cond_eq_ite, Bool.and_eq_true,
    Bool.or_eq_true, decide_eq_true_eq] at h ⊢
  by_cases h1 : pos P r % 4 = 1
  · rw [if_pos h1] at h ⊢
    simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨hsl, hle⟩, hc⟩ := h
    rw [slotVal, if_pos (show c.getD (6 + r) 0 < 10000 by omega)]
    have hX : leafX P T r = ((pos P r / 4 : ℕ) : ℝ) - 100000 := by
      simp only [leafX, leafC, leafS, nbeq, nmod, ndiv, cond_eq_ite, if_pos h1]
      first
        | (simp only [Int.ofNat_eq_natCast, Int.cast_natCast, Int.cast_sub, Int.cast_ofNat, Int.cast_zero,
            zero_mul, add_zero]; done)
        | (simp only [ndiv, nsub]; push_cast; ring_nf; done)
        | (push_cast; ring_nf; done)
        | (simp [Int.ofNat_eq_natCast]; done)
        | (norm_num; done)
        | (have e : ((pos P r : ℤ) / 4) = ((pos P r / 4 : ℕ) : ℤ) := by omega
           rw [e]; push_cast; ring)
    unfold val kval
    rw [hX]
    set sl := c.getD (6 + r) 0
    set xe := pos P r / 4
    rcases hc with hc | hc
    · obtain ⟨q, hq⟩ : ∃ q, xe + 184800 - (102310 + 2 * sl) = 9240 * q :=
        ⟨_, (Nat.div_add_mod _ 9240).symm.trans (by rw [hc, add_zero])⟩
      have : ((xe : ℕ) : ℝ) = 102310 + 2 * sl + 9240 * q - 184800 := by
        have h' : xe + 184800 = 102310 + 2 * sl + 9240 * q := by omega
        have : ((xe + 184800 : ℕ) : ℝ) = ((102310 + 2 * sl + 9240 * q : ℕ) : ℝ) := by rw [h']
        push_cast at this; linarith
      rw [this]
      rw [show Real.pi * ((102310 + 2 * (sl : ℝ) + 9240 * q - 184800 - 100000) / 4620 - 1 / 2) =
        Real.pi * ((sl : ℝ) / 2310) + ((((q : ℤ) - 20 : ℤ)) : ℝ) * (2 * Real.pi) by push_cast; ring]
      rw [Real.cos_add_int_mul_two_pi]; ring_nf
    · obtain ⟨q, hq⟩ : ∃ q, xe + 184800 + 2 * sl - 102310 = 9240 * q :=
        ⟨_, (Nat.div_add_mod _ 9240).symm.trans (by rw [hc, add_zero])⟩
      have : ((xe : ℕ) : ℝ) = 102310 - 2 * sl + 9240 * q - 184800 := by
        have h' : xe + 184800 + 2 * sl = 102310 + 9240 * q := by omega
        have : ((xe + 184800 + 2 * sl : ℕ) : ℝ) = ((102310 + 9240 * q : ℕ) : ℝ) := by rw [h']
        push_cast at this; linarith
      rw [this]
      rw [show Real.pi * ((102310 - 2 * (sl : ℝ) + 9240 * q - 184800 - 100000) / 4620 - 1 / 2) =
        -(Real.pi * ((sl : ℝ) / 2310)) + ((((q : ℤ) - 20 : ℤ)) : ℝ) * (2 * Real.pi) by push_cast; ring]
      rw [Real.cos_add_int_mul_two_pi, Real.cos_neg]; ring_nf
  · rw [if_neg h1] at h ⊢
    by_cases h2 : pos P r % 4 = 2
    · rw [if_pos h2] at h
      simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h
      obtain ⟨⟨⟨⟨⟨hb, hs⟩, hs0⟩, hsl⟩, he0⟩, hc⟩ := h
      set b := pb (pos P r)
      set sl := c.getD (6 + r) 0
      set e0 := c.getD (2 * b) 0 with he0d
      set s0 := c.getD (2 * b + 1) 0 with hs0d
      rw [slotVal, if_neg (show ¬ (10000 * (b + 1) + sl < 10000) by omega), show (10000 * (b + 1) + sl) / 10000 - 1 = b by omega,
        show (10000 * (b + 1) + sl) % 10000 = sl by omega]
      have hX : leafX P T r = ((pc (pos P r) : ℕ) : ℝ) - 100000 +
          (if ps (pos P r) = 0 then 1 else -1) * T b := by
        simp only [leafX, leafC, leafS, leafB, nbeq, nmod, cond_eq_ite, if_neg h1]
        push_cast
        split_ifs <;> simp <;> rfl
      obtain ⟨q, hq⟩ := int_emod_eq hc
      have hq' := congrArg (Int.cast : ℤ → ℝ) hq
      push_cast at hq'
      unfold val bval ybOf
      rw [hX, ← he0d, ← hs0d]
      clear_value b sl e0
      generalize s0 = s0' at *
      by_cases hps : ps (pos P r) = 0 <;> simp only [hps, if_true, if_false] at hq' ⊢ <;>
        interval_cases s0' <;> simp only [sgn, if_true, one_ne_zero, if_false] at hq' ⊢
      · exact cos_shift 0 q (by simp only [sgn, if_true]; linarith)
      · exact cos_shift 1 q (by simp only [sgn, one_ne_zero, if_false]; linarith)
      · exact cos_shift 1 q (by simp only [sgn, one_ne_zero, if_false]; linarith)
      · exact cos_shift 0 q (by simp only [sgn, if_true]; linarith)
    · rw [if_neg h2] at h
      exact absurd h (by simp)

/-! ### The multiset of values -/

lemma coe_flatMap {α : Type*} (l : List ℕ) (f : ℕ → List α) :
    ((l.flatMap f : List α) : Multiset α) = (l.map (fun a => ((f a : List α) : Multiset α))).sum := by
  induction l with
  | nil => simp
  | cons a l ih => simp [List.flatMap_cons, ← Multiset.coe_add, ih]

lemma PBl_eq : PBl = PB4 := rfl

lemma slotVal_canon {K J : List ℕ} (hK : ∀ k ∈ K, k < 10000) (yb : ℕ → ℝ) :
    (((canon K J).map (slotVal yb) : List ℝ) : Multiset ℝ) =
      ((K : Multiset ℕ).map kval) +
        (((List.range J.length).map (fun b => (((PB4.getD (J.getD b 0) []).map (bval (yb b)) : List ℝ) :
          Multiset ℝ))).sum) := by
  unfold canon
  rw [List.map_append, ← Multiset.coe_add]
  congr 1
  · have : K.map (slotVal yb) = K.map kval :=
      List.map_congr_left (fun k hk => by rw [slotVal, if_pos (hK k hk)])
    rw [this, Multiset.map_coe]
  · rw [range'_eq, List.map_flatMap, coe_flatMap]
    congr 1
    apply List.map_congr_left
    intro b _
    rw [getL_eq, getN_eq, PBl_eq, List.map_map]
    congr 1
    apply List.map_congr_left
    intro e he
    have := PBl_le _ e (by rw [PBl_eq]; exact he)
    simp only [Function.comp, slotVal, nadd, nmul]
    rw [if_neg (by omega), show (10000 * (b + 1) + e) / 10000 - 1 = b by omega,
      show (10000 * (b + 1) + e) % 10000 = e by omega]

/-- **Kept leaves with slot certificates are pieces of the family.** -/
theorem conv_sound {K J : List ℕ} {P : ℕ} {c : List ℕ} (hK : ∀ k ∈ K, k < 10000)
    (h : convCheck K J P c = true) (T : ℕ → ℝ) :
    InFamily (K, J) (((List.range 6).map (val (leafX P T)) : List ℝ) : Multiset ℝ) := by
  unfold convCheck at h
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨-, h0⟩, h1⟩, h2⟩, h3⟩, h4⟩, h5⟩, hs⟩ := h
  refine ⟨(List.range J.length).map (fun b => (J.getD b 0, ybOf c T b)), ?_, ?_⟩
  · rw [List.map_map]
    have : (List.range J.length).map (Prod.fst ∘ fun b => (J.getD b 0, ybOf c T b)) = J := by
      apply List.ext_getElem (by simp)
      intro i h1 h2
      simp only [List.getElem_map, List.getElem_range, Function.comp]
      exact List.getD_eq_getElem _ _ h2
    rw [this]
  · have hv : (List.range 6).map (val (leafX P T)) =
        ((List.range 6).map (slotCode P c)).map (slotVal (ybOf c T)) := by
      rw [List.map_map]
      apply List.map_congr_left
      intro r hr
      have hr6 := List.mem_range.mp hr
      interval_cases r
      · exact posOK_val h0 T
      · exact posOK_val h1 T
      · exact posOK_val h2 T
      · exact posOK_val h3 T
      · exact posOK_val h4 T
      · exact posOK_val h5 T
    have hp : ((List.range 6).map (slotCode P c)).Perm (canon K J) := by
      rw [show List.range 6 = [0, 1, 2, 3, 4, 5] from rfl]
      exact (isort_perm _).symm.trans (hs ▸ isort_perm _)
    rw [hv, Multiset.coe_eq_coe.mpr (hp.map _), slotVal_canon hK]
    unfold famVals
    congr 1
    rw [List.map_map]
    congr 1

lemma convAll_spec {K J : List ℕ} : ∀ {Ps : List ℕ} {cs : List (List ℕ)},
    convAll K J Ps cs = true → ∀ P ∈ Ps, ∃ c, convCheck K J P c = true
  | [], [], _ => by simp
  | P :: Ps, c :: cs, h => by
    simp only [convAll, Bool.and_eq_true] at h
    intro Q hQ
    rcases List.mem_cons.mp hQ with rfl | hQ
    · exact ⟨c, h.1⟩
    · exact convAll_spec h.2 Q hQ
  | [], _ :: _, h => by simp [convAll] at h
  | _ :: _, [], h => by simp [convAll] at h

end PolygonLines.S3
