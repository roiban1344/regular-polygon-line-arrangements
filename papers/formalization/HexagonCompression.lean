import HexagonChains

/-!
# Unbounded hexagonal chain compression

The geometric operation replaces two unit steps at angle 120 degrees by
their middle direction. Proper nonempty subchains lift through a replacement.
The length of a zero-free hexagonal chain is unrestricted.
-/

namespace HexagonCompression

open HexagonChains

abbrev Steps := Multiset (Fin 6)

def sumM (M : Steps) : ℤ × ℤ := (M.map direction).sum

@[simp] theorem sumM_zero : sumM 0 = 0 := by simp [sumM]

@[simp] theorem sumM_cons (i : Fin 6) (M : Steps) :
    sumM (i ::ₘ M) = direction i + sumM M := by simp [sumM]

@[simp] theorem sumM_singleton (i : Fin 6) : sumM ({i} : Steps) = direction i := by
  exact (sumM_cons i 0).trans (by rw [sumM_zero,add_zero])

def ZeroFree (M : Steps) : Prop :=
  ∀ S : Steps, S ≤ M → 0 < S.card → sumM S ≠ 0

def ProperResult (M : Steps) (r : ℤ × ℤ) : Prop :=
  ∃ S : Steps, S ≤ M ∧ 0 < S.card ∧ S.card < M.card ∧ sumM S = r

def Compressible (M : Steps) : Prop :=
  ∃ (i j k : Fin 6) (rest : Steps),
    M = i ::ₘ j ::ₘ rest ∧ direction i + direction j = direction k

def Terminal (M : Steps) : Prop := ¬ Compressible M

/-- A chosen submultiset lifts through one replacement. In particular, a
nonempty proper selection lifts to a nonempty proper selection. -/
theorem lift_choice (i j k : Fin 6) (rest S : Steps)
    (hmerge : direction i + direction j = direction k) (hS : S ≤ k ::ₘ rest) :
    ∃ T : Steps, T ≤ i ::ₘ j ::ₘ rest ∧ sumM T = sumM S ∧
      S.card ≤ T.card ∧ (S.card < (k ::ₘ rest).card → T.card < (i ::ₘ j ::ₘ rest).card) := by
  by_cases hk : k ∈ S
  · let U := S.erase k
    have he : k ::ₘ U = S := Multiset.cons_erase hk
    have hU : U ≤ rest := (Multiset.cons_le_cons_iff k).mp (he ▸ hS)
    have hc : U.card + 1 = S.card := by
      simpa only [Multiset.card_cons] using congrArg Multiset.card he
    refine ⟨i ::ₘ j ::ₘ U, Multiset.cons_le_cons i (Multiset.cons_le_cons j hU), ?_,
      ?_, ?_⟩
    · calc
        sumM (i ::ₘ j ::ₘ U) = sumM (k ::ₘ U) := by simp only [sumM_cons, ← add_assoc, hmerge]
        _ = sumM S := congrArg sumM he
    · simp only [Multiset.card_cons]; omega
    · simp only [Multiset.card_cons]; omega
  · have hsub : S ≤ rest := (Multiset.le_cons_of_notMem hk).mp hS
    refine ⟨S, hsub.trans ((Multiset.le_cons_self rest j).trans
      (Multiset.le_cons_self _ i)), rfl, le_rfl, ?_⟩
    simp only [Multiset.card_cons]; omega

private theorem lift_proper (i j k : Fin 6) (rest : Steps)
    (hmerge : direction i + direction j = direction k) (r : ℤ × ℤ)
    (h : ProperResult (k ::ₘ rest) r) : ProperResult (i ::ₘ j ::ₘ rest) r := by
  obtain ⟨S,hS,hpos,hlt,hsum⟩ := h
  obtain ⟨T,hT,he,hc,hp⟩ := lift_choice i j k rest S hmerge hS
  exact ⟨T,hT,by omega,hp hlt,he.trans hsum⟩

private theorem compressed_zero_free (i j k : Fin 6) (rest : Steps)
    (hmerge : direction i + direction j = direction k)
    (hz : ZeroFree (i ::ₘ j ::ₘ rest)) : ZeroFree (k ::ₘ rest) := by
  intro S hS hpos hsum
  obtain ⟨T,hT,he,hc,_⟩ := lift_choice i j k rest S hmerge hS
  exact hz T hT (by omega) (he.trans hsum)

/-- Every zero-free chain shrinks to a terminal chain. All proper resultants
of the shorter chain are realized as proper resultants of the original. -/
theorem normalize (M : Steps) (hz : ZeroFree M) :
    ∃ N : Steps, Terminal N ∧ ZeroFree N ∧ sumM N = sumM M ∧
      ∀ r, ProperResult N r → ProperResult M r := by
  classical
  by_cases h : Compressible M
  · obtain ⟨i,j,k,rest,rfl,hmerge⟩ := h
    obtain ⟨N,ht,hz',hsum,hlift⟩ :=
      normalize (k ::ₘ rest) (compressed_zero_free i j k rest hmerge hz)
    refine ⟨N,ht,hz',hsum.trans ?_,fun r h => lift_proper i j k rest hmerge r (hlift r h)⟩
    simp only [sumM_cons,← add_assoc,hmerge]
  · exact ⟨M,h,hz,rfl,fun _ h => h⟩
termination_by M.card
decreasing_by
  simp_wf
  simp_all

def next (i : Fin 6) : Fin 6 := i+1

def prev (i : Fin 6) : Fin 6 := i-1

private theorem direction_ne_zero (i : Fin 6) : direction i ≠ 0 := by
  fin_cases i <;> decide

private theorem direction_injective : Function.Injective direction := by
  intro i j
  fin_cases i <;> fin_cases j <;> decide

/-- The local angle alternatives for two distinct hexagon directions. -/
private theorem pair_alternatives (i j : Fin 6) (hne : i ≠ j) :
    direction i + direction j = 0 ∨
    (∃ k : Fin 6, direction i + direction j = direction k) ∨
    j = next i ∨ i = next j := by
  revert hne
  fin_cases i <;> fin_cases j <;> decide

private theorem merge_pair (i j k : Fin 6)
    (h : direction i + direction j = direction k) :
    (i = prev k ∧ j = next k) ∨ (i = next k ∧ j = prev k) := by
  revert h
  fin_cases i <;> fin_cases j <;> fin_cases k <;> decide

private theorem opposite_after_two_merges (i j l t k : Fin 6)
    (h₁ : direction i + direction j = direction l)
    (h₂ : direction l + direction t = direction k) :
    direction i + direction t = 0 ∨ direction j + direction t = 0 := by
  have ha (k : Fin 6) : direction (prev (prev k)) + direction (next k) = 0 := by
    fin_cases k <;> decide
  have hb (k : Fin 6) : direction (next (next k)) + direction (prev k) = 0 := by
    fin_cases k <;> decide
  rcases merge_pair l t k h₂ with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · rcases merge_pair i j _ h₁ with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact Or.inl (ha k)
    · exact Or.inr (ha k)
  · rcases merge_pair i j _ h₁ with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact Or.inr (hb k)
    · exact Or.inl (hb k)

private theorem pair_decompose (M : Steps) (i j : Fin 6)
    (hi : i ∈ M) (hj : j ∈ M) (hne : i ≠ j) :
    ∃ rest : Steps, M = i ::ₘ j ::ₘ rest := by
  have hj' : j ∈ M.erase i := (Multiset.mem_erase_of_ne hne.symm).mpr hj
  exact ⟨(M.erase i).erase j,
    (Multiset.cons_erase hi).symm.trans (congrArg (fun U => i ::ₘ U) (Multiset.cons_erase hj').symm)⟩

private theorem terminal_pair (M : Steps) (ht : Terminal M) (hz : ZeroFree M)
    (i j : Fin 6) (hi : i ∈ M) (hj : j ∈ M) :
    i = j ∨ j = next i ∨ i = next j := by
  by_cases hne : i = j
  · exact Or.inl hne
  · right
    obtain ⟨R,he⟩ := pair_decompose M i j hi hj hne
    rcases pair_alternatives i j hne with h0 | ⟨k,hk⟩ | ha
    · exfalso
      apply hz (i ::ₘ j ::ₘ 0)
      · rw [he]
        exact Multiset.cons_le_cons _ (Multiset.cons_le_cons _ (Multiset.zero_le _))
      · simp
      · simp [h0]
    · exact (ht ⟨i,j,k,R,he,hk⟩).elim
    · exact ha

private theorem adjacent_edge_intersection (i j : Fin 6) :
    (i = j ∨ j = next i ∨ i = next j) →
    (next i = j ∨ j = next (next i) ∨ next i = next j) →
    j = i ∨ j = next i := by
  fin_cases i <;> fin_cases j <;> decide

/-- A terminal nonempty zero-free chain is contained in two adjacent
directions. -/
theorem terminal_adjacent_support (M : Steps) (ht : Terminal M)
    (hz : ZeroFree M) (hn : 0 < M.card) :
    ∃ i : Fin 6, ∀ j : Fin 6, j ∈ M → j = i ∨ j = next i := by
  obtain ⟨i,hi⟩ := Multiset.card_pos_iff_exists_mem.mp hn
  by_cases hs : ∀ j : Fin 6, j ∈ M → j = i
  · exact ⟨i,fun j hj => Or.inl (hs j hj)⟩
  · push Not at hs
    obtain ⟨j,hj,hne⟩ := hs
    have he (a : Fin 6) (ha : a ∈ M) (hb : next a ∈ M) :
        ∀ b : Fin 6, b ∈ M → b = a ∨ b = next a := by
      intro b hb'
      exact adjacent_edge_intersection a b (terminal_pair M ht hz a b ha hb')
        (terminal_pair M ht hz (next a) b hb hb')
    rcases terminal_pair M ht hz i j hi hj with heq | h | h
    · exact (hne heq.symm).elim
    · exact ⟨i,he i hi (h ▸ hj)⟩
    · exact ⟨j,he j hj (h ▸ hi)⟩

private theorem next_ne (i : Fin 6) : i ≠ next i := by fin_cases i <;> decide

private theorem sumM_eq_counts (M : Steps) (i j : Fin 6) (hne : i ≠ j)
    (hs : ∀ k, k ∈ M → k = i ∨ k = j) :
    sumM M = M.count i • direction i + M.count j • direction j := by
  induction M using Multiset.induction_on with
  | empty => simp
  | cons k M ih =>
    rw [sumM_cons, ih (fun a ha => hs a (Multiset.mem_cons_of_mem ha))]
    rcases hs k (Multiset.mem_cons_self _ _) with rfl | rfl
    · rw [Multiset.count_cons_self, Multiset.count_cons_of_ne hne.symm, add_nsmul]
      simp only [one_nsmul]
      abel
    · rw [Multiset.count_cons_of_ne hne, Multiset.count_cons_self, add_nsmul]
      simp only [one_nsmul]
      abel

private theorem adjacent_count (M : Steps) (i : Fin 6)
    (hs : ∀ j, j ∈ M → j = i ∨ j = next i) (k : Fin 6) :
    M.count k = if k = i then M.count i else if k = next i then M.count (next i) else 0 := by
  split
  · rename_i h
    rw [h]
  · rename_i h
    split
    · rename_i h'
      rw [h']
    · rename_i h'
      exact Multiset.count_eq_zero.mpr (fun hm => (hs k hm).elim h h')

set_option maxHeartbeats 4000000 in
/-- A nonnegative combination of adjacent directions has a unique
multiset representation, even on the boundaries of the six sectors. -/
private theorem adjacent_counts_unique (i j k : Fin 6) (a b c d : ℕ)
    (h : a • direction i + b • direction (next i) =
      c • direction j + d • direction (next j)) :
    (if k = i then a else if k = next i then b else 0) =
      (if k = j then c else if k = next j then d else 0) := by
  have hx := congrArg Prod.fst h
  have hy := congrArg Prod.snd h
  fin_cases i <;> fin_cases j <;>
    norm_num [direction,next,Fin.add_def,nsmul_eq_mul] at hx hy <;>
    fin_cases k <;> norm_num [next,Fin.add_def] <;> omega

theorem terminal_unique (M N : Steps) (htM : Terminal M) (htN : Terminal N)
    (hzM : ZeroFree M) (hzN : ZeroFree N) (hM : 0 < M.card) (hN : 0 < N.card)
    (h : sumM M = sumM N) : M = N := by
  obtain ⟨i,hi⟩ := terminal_adjacent_support M htM hzM hM
  obtain ⟨j,hj⟩ := terminal_adjacent_support N htN hzN hN
  rw [sumM_eq_counts M i (next i) (next_ne i) hi,
      sumM_eq_counts N j (next j) (next_ne j) hj] at h
  apply Multiset.ext'
  intro k
  rw [adjacent_count M i hi k, adjacent_count N j hj k]
  exact adjacent_counts_unique i j k _ _ _ _ h

private theorem singleton_terminal (k : Fin 6) : Terminal ({k} : Steps) := by
  rintro ⟨i,j,h,R,he,_⟩
  have hc := congrArg Multiset.card he
  simp at hc

private theorem singleton_zero_free (k : Fin 6) : ZeroFree ({k} : Steps) := by
  intro S hS hpos
  have he : S = {k} :=
    Multiset.eq_of_le_of_card_le hS (by simp only [Multiset.card_singleton]; omega)
  rw [he,sumM_singleton]
  exact direction_ne_zero k

/-- A zero-free hexagonal chain of unit resultant is either a single step
or the two neighboring steps forming an equilateral detour. -/
theorem unit_chain_shape (M : Steps) (hz : ZeroFree M)
    (k : Fin 6) (he : sumM M = direction k) :
    M = {k} ∨ M = prev k ::ₘ next k ::ₘ 0 := by
  classical
  by_cases hc : Compressible M
  · obtain ⟨i,j,l,R,rfl,hmerge⟩ := hc
    have he' : sumM (l ::ₘ R) = direction k := by
      rw [sumM_cons, ← hmerge, add_assoc, ← sumM_cons, ← sumM_cons, he]
    rcases unit_chain_shape (l ::ₘ R) (compressed_zero_free i j l R hmerge hz) k he' with hs | hs
    · have hR : R = 0 := by
        have hcard := congrArg Multiset.card hs
        simp at hcard
        exact hcard
      subst R
      have hl : l = k := direction_injective (by simpa using he')
      right
      rcases merge_pair i j k (hl ▸ hmerge) with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
      · rfl
      · exact Multiset.cons_swap _ _ _
    · have hR : R.card = 1 := by
        have hcard := congrArg Multiset.card hs
        simp at hcard
        exact hcard
      obtain ⟨t,rfl⟩ := Multiset.card_eq_one.mp hR
      have h₂ : direction l + direction t = direction k := by simpa using he'
      exfalso
      rcases opposite_after_two_merges i j l t k hmerge h₂ with h | h
      · apply hz (i ::ₘ t ::ₘ 0)
        · exact Multiset.cons_le_cons _ (Multiset.le_cons_self _ _)
        · simp
        · simpa using h
      · apply hz (j ::ₘ t ::ₘ 0)
        · exact Multiset.le_cons_self _ _
        · simp
        · simpa using h
  · have hpos : 0 < M.card := by
      by_contra! h
      have hm : M = 0 := Multiset.card_eq_zero.mp (by omega)
      exact direction_ne_zero k (by simpa [hm] using he.symm)
    exact Or.inl (terminal_unique M ({k} : Steps) hc (singleton_terminal k)
      hz (singleton_zero_free k) hpos (by simp) (by simpa))
termination_by M.card
decreasing_by
  simp_wf
  simp_all

/-- If the resultant is a single unit step and the original chain has at
least two steps, the last merge exposes the same adjacent direction. -/
theorem unit_proper_resultant (M : Steps) (hz : ZeroFree M) (hmin : 2 ≤ M.card)
    (k : Fin 6) (he : sumM M = direction k) : ProperResult M (direction (next k)) := by
  rcases unit_chain_shape M hz k he with rfl | rfl
  · simp at hmin
  · exact ⟨{next k},Multiset.singleton_le.mpr (by simp),by simp,by simp,by simp⟩

/-- Unrestricted common-proper-resultant theorem for any nonzero common
endpoint. The former bounded table is a special case. -/
theorem multiset_groups_common_resultant {I : Type*} (groups : I → Steps)
    (F : ℤ × ℤ) (hF : F ≠ 0)
    (hmin : ∀ i, 2 ≤ (groups i).card)
    (hzero : ∀ i, ZeroFree (groups i))
    (heq : ∀ i, sumM (groups i) = F) :
    ∃ r : ℤ × ℤ, r ≠ 0 ∧ ∀ i, ProperResult (groups i) r := by
  classical
  rcases isEmpty_or_nonempty I with hI | hI
  · let := hI
    exact ⟨direction 0,direction_ne_zero 0,fun i => isEmptyElim i⟩
  · obtain ⟨i₀⟩ := hI
    obtain ⟨N,ht,hz,hsum,_⟩ := normalize (groups i₀) (hzero i₀)
    have hNF := hsum.trans (heq i₀)
    have hpos : 0 < N.card := by
      by_contra! h
      have he : N = 0 := Multiset.card_eq_zero.mp (by omega)
      exact hF (by simpa [he] using hNF.symm)
    by_cases hcard : N.card = 1
    · obtain ⟨k,hk⟩ := Multiset.card_eq_one.mp hcard
      have hFk : F = direction k := by simpa [hk] using hNF.symm
      exact ⟨direction (next k),direction_ne_zero _,fun i =>
        unit_proper_resultant (groups i) (hzero i) (hmin i) k ((heq i).trans hFk)⟩
    · obtain ⟨k,hk⟩ := Multiset.card_pos_iff_exists_mem.mp hpos
      refine ⟨direction k,direction_ne_zero k,fun i => ?_⟩
      obtain ⟨Ni,hti,hzi,hi,hlift⟩ := normalize (groups i) (hzero i)
      have hiF := hi.trans (heq i)
      have hipos : 0 < Ni.card := by
        by_contra! h
        have he : Ni = 0 := Multiset.card_eq_zero.mp (by omega)
        exact hF (by simpa [he] using hiF.symm)
      have he := terminal_unique Ni N hti ht hzi hz hipos hpos (hiF.trans hNF.symm)
      apply hlift
      rw [he]
      exact ⟨{k},Multiset.singleton_le.mpr hk,by simp,by simp; omega,by simp⟩

@[simp] theorem sumM_coe (l : List (Fin 6)) : sumM (l : Steps) = resultant l := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    change sumM (i ::ₘ (l : Steps)) = resultant (i::l)
    rw [sumM_cons,ih]
    rfl

private theorem exists_sublist_of_le (S : Steps) (l : List (Fin 6))
    (hS : S ≤ (l : Steps)) :
    ∃ t : List (Fin 6), t.Sublist l ∧ (t : Steps) = S := by
  have hs : List.Subperm S.toList l := Multiset.coe_le.mp (by simpa using hS)
  obtain ⟨t,hperm,hsub⟩ := hs
  exact ⟨t,hsub,(Multiset.coe_eq_coe.mpr hperm).trans (Multiset.coe_toList S)⟩

private theorem list_zero_free (l : List (Fin 6))
    (hzero : (0,0) ∉ properResultants l) (hn : resultant l ≠ 0) :
    ZeroFree (l : Steps) := by
  intro S hS hpos hsum
  by_cases hlt : S.card < l.length
  · obtain ⟨t,ht,he⟩ := exists_sublist_of_le S l hS
    have hc : t.length = S.card := by
      simpa only [Multiset.coe_card] using congrArg Multiset.card he
    have hresult : resultant t = (0,0) := by
      rw [← sumM_coe,he]
      exact hsum
    apply hzero
    apply List.mem_map.mpr
    refine ⟨t,?_ ,hresult⟩
    simp only [List.mem_filter, List.mem_sublists, Bool.and_eq_true,
      decide_eq_true_eq]
    exact ⟨ht,by omega,by omega⟩
  · have he : S = (l : Steps) :=
      Multiset.eq_of_le_of_card_le hS (by rw [Multiset.coe_card]; omega)
    rw [he,sumM_coe] at hsum
    exact hn hsum

/-- The version for arbitrary lists, preserving the multiplicities and
sublist interpretation used in the polygon-intersection paper. -/
theorem groups_common_resultant_unbounded {I : Type*} (groups : I → List (Fin 6))
    (F : ℤ × ℤ) (hF : F ≠ 0)
    (hmin : ∀ i, 2 ≤ (groups i).length)
    (hzero : ∀ i, (0,0) ∉ properResultants (groups i))
    (heq : ∀ i, resultant (groups i) = F) :
    ∃ r : ℤ × ℤ, r ≠ 0 ∧ ∀ i, ∃ t : List (Fin 6),
      t.Sublist (groups i) ∧ 0 < t.length ∧
      t.length < (groups i).length ∧ resultant t = r := by
  have hz (i : I) : ZeroFree (groups i : Steps) :=
    list_zero_free _ (hzero i) (by rw [heq i]; exact hF)
  obtain ⟨r,hr,hs⟩ := multiset_groups_common_resultant (fun i => (groups i : Steps))
    F hF (fun i => by simpa using hmin i) hz (fun i => by simpa using heq i)
  refine ⟨r,hr,fun i => ?_⟩
  obtain ⟨S,hS,hpos,hlt,hresult⟩ := hs i
  obtain ⟨t,ht,he⟩ := exists_sublist_of_le S (groups i) hS
  have hc : t.length = S.card := by simpa only [Multiset.coe_card] using congrArg Multiset.card he
  rw [Multiset.coe_card] at hlt
  refine ⟨t,ht,by omega,by omega,?_⟩
  rw [← sumM_coe,he]
  exact hresult

#print axioms normalize
#print axioms terminal_adjacent_support
#print axioms terminal_unique
#print axioms unit_chain_shape
#print axioms unit_proper_resultant
#print axioms multiset_groups_common_resultant
#print axioms groups_common_resultant_unbounded

end HexagonCompression
