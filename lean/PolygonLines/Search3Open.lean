import PolygonLines.Search3Block
import PolygonLines.Search3Group

/-!
# A consistent child exists: opening a block

The first position of a block in the search order opens it: its value becomes the parameter
`T_b`. For the group blocks the parameter `y` of the member is changed so that the slot is `0` and
the sign `+` (`blockVals_shift`).
-/

namespace PolygonLines.S3

open PolygonLines

lemma blocksM_congr {y y' : ℕ → ℝ} {rb : List (List ℕ)}
    (h : ∀ b < rb.length, (((rb.getD b []).map (bval (y b)) : List ℝ) : Multiset ℝ) =
      (((rb.getD b []).map (bval (y' b)) : List ℝ) : Multiset ℝ)) : blocksM y rb = blocksM y' rb := by
  unfold blocksM
  congr 1
  apply List.ext_getElem (by simp)
  intro i h1 h2
  simp only [List.getElem_mapIdx]
  have := h i (by simpa using h1)
  rw [List.getD_eq_getElem _ _ (by simpa using h1)] at this
  rw [Multiset.map_coe, Multiset.map_coe]
  exact this

lemma blocksM_erase {y : ℕ → ℝ} {rb : List (List ℕ)} {b e : ℕ} (hb : b < rb.length)
    (he : e ∈ rb.getD b []) :
    (blocksM y rb).erase (bval (y b) e) = blocksM y (rb.set b ((rb.getD b []).erase e)) := by
  unfold blocksM
  have hb' : b < (rb.mapIdx (fun b (L : List ℕ) => ((L : Multiset ℕ).map (bval (y b))))).length := by simpa using hb
  rw [sum_set_erase _ b hb' (by
    simp only [List.getElem_mapIdx]
    rw [List.getD_eq_getElem _ _ hb] at he
    exact Multiset.mem_map_of_mem _ (by simpa using he))]
  congr 1
  rw [List.mapIdx_set]
  congr 1
  simp only [List.getElem_mapIdx]
  rw [List.getD_eq_getElem _ _ hb] at he ⊢
  rw [map_erase_of_mem _ (by simpa using he), Multiset.coe_erase]

/-- The data of the opening: the first slot `e0`, its sign `s0`, and the new parameter `yb`. -/
lemma open_data {J : List ℕ} {X T y : ℕ → ℝ} {r : ℕ} {rs : List ℕ} {st : St}
    (hI : Inv J X T y (r :: rs) st) (hJ : ∀ j ∈ J, j < 4) {b e : ℕ} (hb : b < st.rb.length)
    (ho : st.opn.getD b 0 = 0) (he : e ∈ st.rb.getD b []) (hv : bval (y b) e = val X r) :
    ∃ e0 s0 : ℕ, ∃ yb : ℝ, ∃ m : ℤ, s0 < 2 ∧ e0 ∈ st.rb.getD b [] ∧
      e0 ∈ (if J.getD b 0 = 3 then dedupN (st.rb.getD b []) else [0]) ∧
      s0 ∈ (if J.getD b 0 = 3 then [0, 1] else [0]) ∧
      X r / 4620 - 1 / 2 = sgn s0 * (yb + 2 * (e0 : ℝ) / 2310) + 2 * m ∧
      ((((st.rb.getD b []).map (bval yb)) : List ℝ) : Multiset ℝ) =
        ((((st.rb.getD b []).map (bval (y b))) : List ℝ) : Multiset ℝ) := by
  unfold bval val at hv
  obtain ⟨s, hs, m, hm⟩ := cos_eq_cos_pi hv
  have hbJ : b < J.length := hI.lenb ▸ hb
  have hfull := hI.full b hbJ ho
  have hj : J.getD b 0 < 4 := hJ _ (by rw [List.getD_eq_getElem _ _ hbJ]; exact List.getElem_mem _)
  by_cases h3 : J.getD b 0 = 3
  · refine ⟨e, s, y b, m, hs, he, ?_, ?_, hm, rfl⟩
    · rw [if_pos h3]; exact mem_dedupN.mpr he
    · rw [if_pos h3]; interval_cases s <;> simp
  · refine ⟨0, 0, sgn s * (y b + 2 * (e : ℝ) / 2310), m, by norm_num, ?_, by rw [if_neg h3]; simp, by rw [if_neg h3]; simp,
      ?_, ?_⟩
    · rw [hfull]; exact zero_mem_PBl _ hj
    · simp only [sgn, if_true, one_mul, Nat.cast_zero, mul_zero, zero_div, add_zero]; exact hm
    · rw [hfull] at he ⊢
      exact blockVals_shift (by omega) he hs (y b)

lemma getD_set_ne {α : Type*} {l : List α} {i j : ℕ} {x d : α} (h : i ≠ j) :
    (l.set i x).getD j d = l.getD j d := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_set_ne h]

lemma getD_set_self {α : Type*} {l : List α} {i : ℕ} {x d : α} (h : i < l.length) :
    (l.set i x).getD i d = x := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_set_self h]

lemma boxSem_transfer {B B' : ℕ} {T T' : ℕ → ℝ} {b : ℕ} (h1 : blo B' b = blo B b)
    (h2 : bhi B' b = bhi B b) (hT : T' b = T b) (h : BoxSem B T b) : BoxSem B' T' b := by
  unfold BoxSem at *; rw [h1, h2, hT]; exact h

lemma posSem_transfer {X T T' : ℕ → ℝ} {v r : ℕ} (hT : v % 4 = 2 → T' (pb v) = T (pb v))
    (h : PosSem X T v r) : PosSem X T' v r := by
  rcases h with h | h | ⟨h2, hx⟩
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr ⟨h2, by rw [hT h2]; exact hx⟩)

/-- **The child that opens a block.** -/
theorem child_open {J : List ℕ} {X T y : ℕ → ℝ} {r : ℕ} {rs : List ℕ} {st : St} (hX : InSimp X)
    (hI : Inv J X T y (r :: rs) st) (hJ : ∀ j ∈ J, j < 4) {b e : ℕ} (hb : b < st.rb.length)
    (ho : st.opn.getD b 0 = 0) (he : e ∈ st.rb.getD b []) (hv : bval (y b) e = val X r) :
    ∃ st' ∈ kidsOpen J st r b, ∃ T' y', Inv J X T' y' rs st' := by
  obtain ⟨e0, s0, yb, m, hs0, he0, he0l, hs0l, hrel, hmul⟩ := open_data hI hJ hb ho he hv
  have hr6 : r < 6 := hI.lt6 r List.mem_cons_self
  have hp0 : pos st.P r = 0 := (hI.rem r hr6).mp List.mem_cons_self
  have hbJ : b < J.length := hI.lenb ▸ hb
  have hbo : b < st.opn.length := hI.leno ▸ hbJ
  have hb3 : b < 3 := lt_of_lt_of_le hbJ hI.len3
  obtain ⟨c1, c2, c3, c4, c5⟩ := code_spec (c := 100000) (b := b) (s := 0) (by unfold V; norm_num)
    (by omega) (by norm_num)
  simp only [mul_zero, add_zero] at c1 c2 c3 c4 c5
  have hpr : pos (st.P + (2 + 4 * (100000 + V * b)) * W ^ r) r = 2 + 4 * (100000 + V * b) :=
    pos_add_self hp0 c5
  have hpo : ∀ r', r' ≠ r → pos (st.P + (2 + 4 * (100000 + V * b)) * W ^ r) r' = pos st.P r' :=
    fun r' h => pos_add_ne hp0 c5 h
  have hLV : LOe r < V := by have := LOe_le r; unfold V; omega
  have hHV : HIe r < V := by have := HIe_le' r; unfold V; omega
  obtain ⟨bx1, bx2, bx3⟩ := box_reset (B := st.B) (b := b) hLV hHV
  have hne : ∀ r' < 6, pos st.P r' % 4 = 2 → pb (pos st.P r') ≠ b := by
    intro r' hr' h2 heq
    have := (hI.blk r' hr' h2).2
    rw [heq] at this
    exact this ho
  have hrange := range_of hX hr6
  set T' := Function.update T b (X r) with hT'
  set y' := Function.update y b yb with hy'
  set P' := st.P + (2 + 4 * (100000 + V * b)) * W ^ r with hP'
  set B0 := st.B - (blo st.B b * V ^ (2 * b) + bhi st.B b * V ^ (2 * b + 1)) + LOe r * V ^ (2 * b) +
    HIe r * V ^ (2 * b + 1) with hB0
  set opn' := st.opn.set b (1 + (2 * e0 + s0)) with hopn'
  have hboxb : BoxSem B0 T' b := by
    unfold BoxSem; rw [bx1, bx2]; simp only [hT', Function.update_self]; exact hrange
  have hS : SemB X T' P' B0 (omask opn') := by
    obtain ⟨⟨h1, h2⟩, h3⟩ := hI.sem
    refine ⟨⟨fun r' hr' => ?_, fun r' hr' h => ?_⟩, fun b'' hb'' hbit => ?_⟩
    · by_cases e' : r' = r
      · subst e'
        rw [hpr]
        right; right
        refine ⟨c1, ?_⟩
        rw [c2, c3, c4, if_pos rfl]
        simp only [hT', Function.update_self]
        push_cast; ring
      · rw [hpo r' e']
        exact posSem_transfer (fun h2' => by
          simp only [hT']; rw [Function.update_of_ne (hne r' hr' h2')]) (h1 r' hr')
    · by_cases e' : r' = r
      · subst e'
        rw [hpr, c3]
        exact hboxb
      · rw [hpo r' e'] at h ⊢
        have hnb := hne r' hr' h
        exact boxSem_transfer (bx3 _ hnb).1 (bx3 _ hnb).2
          (by simp only [hT']; rw [Function.update_of_ne hnb]) (h2 r' hr' h)
    · rw [omask_bit] at hbit
      by_cases eb : b'' = b
      · subst eb; exact hboxb
      · have hbit' : st.opn.getD b'' 0 ≠ 0 := by
          rw [hopn', getD_set_ne (Ne.symm eb)] at hbit
          intro h0; rw [h0] at hbit; simp at hbit
        have := h3 b'' hb'' (by rw [omask_bit, if_neg hbit'])
        exact boxSem_transfer (bx3 _ eb).1 (bx3 _ eb).2
          (by simp only [hT']; rw [Function.update_of_ne eb]) this
  obtain ⟨N, hN, hSN⟩ := tighten_sound hX hS
  refine ⟨⟨P', N, st.remC, st.rb.set b ((st.rb.getD b []).erase e0), opn'⟩, ?_, T', y', ?_⟩
  · unfold kidsOpen
    rw [flatMapN_eq, List.mem_flatMap]
    have hgrp : (!Nat.beq (getN 0 J b) 3) = !decide (J.getD b 0 = 3) := by rw [getN_eq, nbeq]
    refine ⟨e0, ?_, ?_⟩
    · rw [hgrp, getL_eq]
      by_cases h3 : J.getD b 0 = 3
      · rw [if_pos h3] at he0l; simp only [h3, decide_true, Bool.not_true, cond_false]; exact he0l
      · rw [if_neg h3] at he0l; simp only [h3, decide_false, Bool.not_false, cond_true]; exact he0l
    · rw [filterMapN_eq, List.mem_filterMap]
      refine ⟨s0, ?_, ?_⟩
      · rw [hgrp]
        by_cases h3 : J.getD b 0 = 3
        · rw [if_pos h3] at hs0l; simp only [h3, decide_true, Bool.not_true, cond_false]; exact hs0l
        · rw [if_neg h3] at hs0l; simp only [h3, decide_false, Bool.not_false, cond_true]; exact hs0l
      · simp only [nadd, nmul, npow, nsub, nbeq, cond_eq_ite, OFF, setN_eq, setL_eq, eraseN_eq, getL_eq]
        rw [hN]
        simp
        exact ⟨rfl, rfl⟩
  · have hnd := hI.nodup
    rw [List.nodup_cons] at hnd
    refine ⟨hSN, hnd.2, fun r' h => hI.lt6 r' (List.mem_cons_of_mem _ h), fun r' hr' => ?_, ?_,
      by simp [hI.lenb], by simp [hopn', hI.leno], hI.len3, fun r' hr' h => ?_, fun b'' hb'' h0 => ?_,
      fun b'' hb'' h0 => ?_, fun b'' e' he' => ?_, hI.consts⟩
    · by_cases e' : r' = r
      · subst e'
        simp only [hpr]
        constructor
        · intro h; exact absurd h hnd.1
        · intro h; omega
      · simp only [hpo r' e']
        rw [← hI.rem r' hr', List.mem_cons]
        simp [e']
    · -- the values
      have hv0 := hI.vals
      unfold mset at hv0 ⊢
      simp only [List.map_cons, ← Multiset.cons_coe] at hv0
      have hcong : blocksM y st.rb = blocksM y' st.rb := by
        apply blocksM_congr
        intro b'' hb''
        by_cases eb : b'' = b
        · subst eb; simp only [hy', Function.update_self]; exact hmul.symm
        · simp only [hy']; rw [Function.update_of_ne eb]
      have hvr : val X r = bval (y' b) e0 := by
        simp only [hy', Function.update_self]
        unfold val bval
        rw [hrel, cos_pi_add_two_mul, cos_pi_sgn]
      have := congrArg (fun M => Multiset.erase M (val X r)) hv0
      simp only [Multiset.erase_cons_head] at this
      simp only
      rw [this, hcong, hvr]
      have hmem : bval (y' b) e0 ∈ blocksM y' st.rb := by
        unfold blocksM
        apply mem_list_sum.mpr
        refine ⟨_, List.getElem_mem (l := st.rb.mapIdx _) (n := b) (by simpa using hb), ?_⟩
        simp only [List.getElem_mapIdx]
        rw [List.getD_eq_getElem _ _ hb] at he0
        exact Multiset.mem_map_of_mem _ (by simpa using he0)
      rw [Multiset.erase_add_right_pos _ hmem, blocksM_erase hb he0]
    · -- blk
      by_cases e' : r' = r
      · subst e'
        simp only [hpr] at h ⊢
        rw [c3]
        refine ⟨hbJ, ?_⟩
        rw [hopn', getD_set_self hbo]; omega
      · simp only [hpo r' e'] at h ⊢
        obtain ⟨h1, h2⟩ := hI.blk r' hr' h
        refine ⟨h1, ?_⟩
        rw [hopn', getD_set_ne (Ne.symm (hne r' hr' h))]; exact h2
    · -- full
      have eb : b'' ≠ b := by
        rintro rfl; rw [hopn', getD_set_self hbo] at h0; omega
      rw [hopn', getD_set_ne (Ne.symm eb)] at h0
      rw [getD_set_ne (Ne.symm eb)]
      exact hI.full b'' hb'' h0
    · -- opened
      by_cases eb : b'' = b
      · subst eb
        rw [hopn', getD_set_self hbo]
        refine ⟨⟨r, hr6, by simp [hT']⟩, by have := hI.slots _ e0 he0; omega, m, ?_⟩
        have e1 : (1 + (2 * e0 + s0) - 1) % 2 = s0 := by omega
        have e2 : (1 + (2 * e0 + s0) - 1) / 2 = e0 := by omega
        rw [e1, e2]
        simp only [hT', hy', Function.update_self]
        exact hrel
      · rw [hopn', getD_set_ne (Ne.symm eb)] at h0 ⊢
        obtain ⟨⟨r0, hr0, hT0⟩, hle, m0, hm0⟩ := hI.opnd b'' hb'' h0
        refine ⟨⟨r0, hr0, by simp only [hT']; rw [Function.update_of_ne eb]; exact hT0⟩, hle, m0, ?_⟩
        simp only [hT', hy']
        rw [Function.update_of_ne eb, Function.update_of_ne eb]
        exact hm0
    · -- slots
      by_cases eb : b'' = b
      · subst eb
        rw [getD_set_self hb] at he'
        exact hI.slots _ e' (List.mem_of_mem_erase he')
      · rw [getD_set_ne (Ne.symm eb)] at he'
        exact hI.slots _ e' he'

/-! ### The child for a later position of an opened block -/

lemma sgn_cases {s : ℕ} (hs : s < 2) : (s = 0 ∧ sgn s = 1) ∨ (s = 1 ∧ sgn s = -1) := by
  interval_cases s <;> simp [sgn]

lemma sx_lt {s0 s1 : ℕ} : sx s0 s1 < 2 := by unfold sx; split_ifs <;> norm_num

set_option maxHeartbeats 1000000 in
/-- **The child for a later position of an opened block.** -/
theorem child_block {J : List ℕ} {X T y : ℕ → ℝ} {r : ℕ} {rs : List ℕ} {st : St} (hX : InSimp X)
    (hI : Inv J X T y (r :: rs) st) {b e : ℕ} (hb : b < st.rb.length)
    (ho : st.opn.getD b 0 ≠ 0) (he : e ∈ st.rb.getD b []) (hv : bval (y b) e = val X r) :
    ∃ st' ∈ kidsBlock st r b ((st.opn.getD b 0 - 1) / 2) ((st.opn.getD b 0 - 1) % 2),
      Inv J X T y rs st' := by
  have hr6 : r < 6 := hI.lt6 r List.mem_cons_self
  have hp0 : pos st.P r = 0 := (hI.rem r hr6).mp List.mem_cons_self
  have hbJ : b < J.length := hI.lenb ▸ hb
  have hb3 : b < 3 := lt_of_lt_of_le hbJ hI.len3
  obtain ⟨⟨r0, hr0, hT0⟩, he0le, m0, hm0⟩ := hI.opnd b hbJ ho
  set e0 := (st.opn.getD b 0 - 1) / 2 with he0
  set s0 := (st.opn.getD b 0 - 1) % 2 with hs0
  have hs0l : s0 < 2 := Nat.mod_lt _ (by norm_num)
  clear_value e0 s0
  have hv' := hv
  unfold bval val at hv
  obtain ⟨s1, hs1, m, hm⟩ := cos_eq_cos_pi hv
  obtain ⟨M, hM⟩ := block_rel hs1 hs0l hm hm0
  have hele : e ≤ 1848 := hI.slots b e he
  have r1 := range_of hX hr6
  have r2 := range_of hX hr0
  rw [← hT0] at r2
  have l1 : (90760 : ℝ) ≤ LOe r := by exact_mod_cast LOe_ge r
  have l2 : (HIe r : ℝ) ≤ 109240 := by exact_mod_cast HIe_le' r
  have l1' : (90760 : ℝ) ≤ LOe r0 := by exact_mod_cast LOe_ge r0
  have l2' : (HIe r0 : ℝ) ≤ 109240 := by exact_mod_cast HIe_le' r0
  have he' : (e : ℝ) ≤ 1848 := by exact_mod_cast hele
  have he0' : (e0 : ℝ) ≤ 1848 := by exact_mod_cast he0le
  have hMb : -4 < M ∧ M < 4 := by
    have : (-4 : ℝ) < M ∧ (M : ℝ) < 4 := by
      rcases sgn_cases (sx_lt (s0 := s0) (s1 := s1)) with ⟨-, h⟩ | ⟨-, h⟩ <;>
      rcases sgn_cases hs1 with ⟨-, h'⟩ | ⟨-, h'⟩ <;> rw [h, h'] at hM <;>
      constructor <;> nlinarith
    exact ⟨by exact_mod_cast this.1, by exact_mod_cast this.2⟩
  obtain ⟨mm, hmm, hmm7⟩ : ∃ mm : ℕ, (mm : ℤ) = M + 3 ∧ mm < 7 := ⟨(M + 3).toNat, by omega, by omega⟩
  set s := sx s0 s1 with hsdef
  set c := blockC e e0 s1 s mm with hc
  clear_value c s
  have hcR : (c : ℝ) = 100000 + 2310 - 2310 * sgn s + 4 * sgn s1 * ((e : ℝ) - e0) + 9240 * M := by
    rw [hc, blockC_cast hele he0le]
    have hmmR : (mm : ℝ) = M + 3 := by exact_mod_cast hmm
    rw [hmmR, hsdef]
    interval_cases s0 <;> interval_cases s1 <;> simp [sx, sgn] <;> ring
  have hXc : X r = (c : ℝ) - 100000 + sgn s * T b := by rw [hcR, hM]; ring
  have hcV : c < V := by
    have hM3 : (M : ℝ) ≤ 3 := by exact_mod_cast (show M ≤ 3 by omega)
    have : (c : ℝ) < 262144 := by
      rw [hcR, hsdef]
      interval_cases s0 <;> interval_cases s1 <;> simp [sx, sgn] <;> linarith
    have h2 : (c : ℝ) < ((262144 : ℕ) : ℝ) := by simpa using this
    have h' : c < 262144 := Nat.cast_lt.mp h2
    exact h'
  have hs2 : s < 2 := by rw [hsdef]; exact sx_lt
  obtain ⟨c1, c2, c3, c4, c5⟩ := code_spec (c := c) (b := b) (s := s) hcV (by omega) hs2
  set code := 2 + 4 * (c + V * (b + 4 * s)) with hcode
  have hpr : pos (st.P + code * W ^ r) r = code := pos_add_self hp0 c5
  have hpo : ∀ r', r' ≠ r → pos (st.P + code * W ^ r) r' = pos st.P r' :=
    fun r' h => pos_add_ne hp0 c5 h
  -- the box of block `b`
  have hbox : BoxSem st.B T b := by
    have := hI.sem.2 b hb3
    rw [omask_bit, if_neg ho] at this
    exact this rfl
  obtain ⟨bl, bh⟩ := hbox
  have ht0 : (0 : ℝ) < T b + 100000 := lt_of_le_of_lt (Nat.cast_nonneg _) bl
  set tl := if s = 1 then c + 100000 - HIe r else LOe r + 100000 - c with htl
  set th := if s = 1 then c + 100000 - LOe r else HIe r + 100000 - c with hth
  clear_value tl th
  have htlt : (tl : ℝ) < T b + 100000 ∧ T b + 100000 < (th : ℝ) := by
    have hLO : LOe r ≤ 100000 := by
      unfold LOe; simp only [nbeq, cond_eq_ite]; split_ifs <;> norm_num
    rcases sgn_cases hs2 with ⟨h, h'⟩ | ⟨h, h'⟩
    · rw [h'] at hXc
      simp only [htl, hth, h, zero_ne_one, if_false]
      constructor
      · rcases le_total c (LOe r + 100000) with hc' | hc'
        · rw [Nat.cast_sub hc']; push_cast; linarith
        · rw [Nat.sub_eq_zero_of_le hc']; simpa using ht0
      · rcases le_total c (HIe r + 100000) with hc' | hc'
        · rw [Nat.cast_sub hc']; push_cast; linarith
        · exfalso
          have : (HIe r : ℝ) + 100000 ≤ c := by exact_mod_cast hc'
          linarith
    · rw [h'] at hXc
      simp only [htl, hth, h, if_true]
      constructor
      · rcases le_total (HIe r) (c + 100000) with hc' | hc'
        · rw [Nat.cast_sub hc']; push_cast; linarith
        · rw [Nat.sub_eq_zero_of_le hc']; simpa using ht0
      · rw [Nat.cast_sub (by omega)]; push_cast; linarith
  set l := max (blo st.B b) tl with hl
  set h := min (bhi st.B b) th with hh
  clear_value l h
  have hlt : (l : ℝ) < T b + 100000 := by
    rcases le_total (blo st.B b) tl with k | k
    · rw [hl, max_eq_right k]; exact htlt.1
    · rw [hl, max_eq_left k]; exact bl
  have hht : T b + 100000 < (h : ℝ) := by
    rcases le_total (bhi st.B b) th with k | k
    · rw [hh, min_eq_left k]; exact bh
    · rw [hh, min_eq_right k]; exact htlt.2
  have hlh : l < h := by exact_mod_cast hlt.trans hht
  obtain ⟨bx1, bx2, bx3⟩ := box_shrink (B := st.B) (b := b) (l := l) (h := h)
    (by rw [hl]; exact le_max_left _ _) hlh (by rw [hh]; exact min_le_left _ _)
  set B0 := st.B + (l - blo st.B b) * V ^ (2 * b) - (bhi st.B b - h) * V ^ (2 * b + 1) with hB0
  have hboxb : BoxSem B0 T b := by
    unfold BoxSem; rw [bx1, bx2]; exact ⟨hlt, hht⟩
  have hS : SemB X T (st.P + code * W ^ r) B0 (omask st.opn) := by
    obtain ⟨⟨h1, h2⟩, h3⟩ := hI.sem
    have tr : ∀ b', BoxSem st.B T b' → BoxSem B0 T b' := by
      intro b' hb'
      by_cases eb : b' = b
      · subst eb; exact hboxb
      · exact boxSem_transfer (bx3 _ eb).1 (bx3 _ eb).2 rfl hb'
    refine ⟨⟨fun r' hr' => ?_, fun r' hr' hh2 => ?_⟩, fun b'' hb'' hbit => tr _ (h3 b'' hb'' hbit)⟩
    · by_cases e' : r' = r
      · subst e'
        rw [hpr]
        right; right
        refine ⟨c1, ?_⟩
        rw [c2, c3, c4, hXc]
        rcases sgn_cases hs2 with ⟨k, k'⟩ | ⟨k, k'⟩ <;> rw [k'] <;> simp [k] <;> ring
      · rw [hpo r' e']; exact h1 r' hr'
    · by_cases e' : r' = r
      · subst e'; rw [hpr, c3]; exact hboxb
      · rw [hpo r' e'] at hh2 ⊢; exact tr _ (h2 r' hr' hh2)
  obtain ⟨N, hN, hSN⟩ := tighten_sound hX hS
  refine ⟨⟨st.P + code * W ^ r, N, st.remC, st.rb.set b ((st.rb.getD b []).erase e), st.opn⟩, ?_, ?_⟩
  · unfold kidsBlock
    simp only [flatMapN_eq, filterMapN_eq, List.mem_flatMap, List.mem_filterMap]
    refine ⟨e, mem_dedupN.mpr (by rw [getL_eq]; exact he), s1, by interval_cases s1 <;> simp,
      mm, by interval_cases mm <;> simp, ?_⟩
    have hsx : (if s0 = s1 then 0 else 1) = s := by rw [hsdef]; rfl
    simp only [nbeq, nblt, nadd, nsub, nmul, npow, cond_eq_ite, OFF, hsx, getL_eq, eraseN_eq,
      setL_eq, ← hc, ← htl, ← hth]
    have e1 : (blo st.B b).max tl = l := by rw [hl]
    have e2 : (bhi st.B b).min th = h := by rw [hh]
    rw [e1, e2, if_pos hlh, show 2 + 4 * (c + V * (b + 4 * s)) = code from hcode.symm, ← hB0, hN]
    simp
  · have hnd := hI.nodup
    rw [List.nodup_cons] at hnd
    refine ⟨hSN, hnd.2, fun r' h => hI.lt6 r' (List.mem_cons_of_mem _ h), fun r' hr' => ?_, ?_,
      by simp [hI.lenb], hI.leno, hI.len3, fun r' hr' h => ?_, fun b'' hb'' h0 => ?_, hI.opnd,
      fun b'' e' he'' => ?_, hI.consts⟩
    · by_cases e' : r' = r
      · subst e'
        simp only [hpr]
        constructor
        · intro h; exact absurd h hnd.1
        · intro h; omega
      · simp only [hpo r' e']
        rw [← hI.rem r' hr', List.mem_cons]
        simp [e']
    · have hv0 := hI.vals
      unfold mset at hv0 ⊢
      simp only [List.map_cons, ← Multiset.cons_coe] at hv0
      have := congrArg (fun M => Multiset.erase M (val X r)) hv0
      simp only [Multiset.erase_cons_head] at this
      simp only
      have hmem : bval (y b) e ∈ blocksM y st.rb := by
        unfold blocksM
        apply mem_list_sum.mpr
        refine ⟨_, List.getElem_mem (l := st.rb.mapIdx _) (n := b) (by simpa using hb), ?_⟩
        simp only [List.getElem_mapIdx]
        rw [List.getD_eq_getElem _ _ hb] at he
        exact Multiset.mem_map_of_mem _ (by simpa using he)
      rw [this, ← hv', Multiset.erase_add_right_pos _ hmem, blocksM_erase hb he]
    · by_cases e' : r' = r
      · subst e'
        simp only [hpr] at h ⊢
        rw [c3]
        exact ⟨hbJ, ho⟩
      · simp only [hpo r' e'] at h ⊢
        exact hI.blk r' hr' h
    · have eb : b'' ≠ b := by rintro rfl; exact ho h0
      rw [getD_set_ne (Ne.symm eb)]
      exact hI.full b'' hb'' h0
    · by_cases eb : b'' = b
      · subst eb
        rw [getD_set_self hb] at he''
        exact hI.slots _ e' (List.mem_of_mem_erase he'')
      · rw [getD_set_ne (Ne.symm eb)] at he''
        exact hI.slots _ e' he''

end PolygonLines.S3
