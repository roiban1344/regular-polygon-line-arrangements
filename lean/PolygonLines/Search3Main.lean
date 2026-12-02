import PolygonLines.Search3Open
import PolygonLines.Search3Cover

/-!
# The search finds every member of a family

If `X` lies on the open simplex and its six values are those of a member of the family `(K, J)`,
then the search for `(K, J)` has a leaf `P` with `X_r = c_r + s_r T_{b_r}` for some parameters `T`
(`exists_leaf`). If every leaf is kept or certified empty (`Cov`), `P` is kept (`exists_kept`).
-/

namespace PolygonLines.S3

open PolygonLines

/-- **A consistent child exists.** -/
theorem child_exists {J : List ℕ} {X T y : ℕ → ℝ} {r : ℕ} {rs : List ℕ} {st : St} (hX : InSimp X)
    (hI : Inv J X T y (r :: rs) st) (hJ : ∀ j ∈ J, j < 4) :
    ∃ st' ∈ children J st r, ∃ T' y', Inv J X T' y' rs st' := by
  have hmem : val X r ∈ mset st y := by
    rw [← hI.vals]; simp
  unfold mset at hmem
  rcases Multiset.mem_add.mp hmem with h | h
  · obtain ⟨k, hk, hkv⟩ := Multiset.mem_map.mp h
    obtain ⟨st', h1, h2⟩ := child_const hX hI (by simpa using hk) hkv
    exact ⟨st', by unfold children; exact List.mem_append_left _ h1, T, y, h2⟩
  · unfold blocksM at h
    obtain ⟨M, hM, hvM⟩ := mem_list_sum.mp h
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hM
    simp only [List.getElem_mapIdx] at hvM
    have hb : i < st.rb.length := by simpa using hi
    obtain ⟨e, he, hev⟩ := Multiset.mem_map.mp hvM
    have he' : e ∈ st.rb.getD i [] := by
      rw [List.getD_eq_getElem _ _ hb]; simpa using he
    by_cases ho : st.opn.getD i 0 = 0
    · obtain ⟨st', h1, T', y', h2⟩ := child_open hX hI hJ hb ho he' hev
      exact ⟨st', mem_children_open hb ho h1, T', y', h2⟩
    · obtain ⟨st', h1, h2⟩ := child_block hX hI hb ho he' hev
      exact ⟨st', mem_children_block hb ho h1, T, y, h2⟩

/-- At a leaf every position is `X_r = c_r + s_r T_{b_r}`. -/
def LeafOf (X : ℕ → ℝ) (P : ℕ) : Prop :=
  ∃ T : ℕ → ℝ, ∀ r < 6, X r = leafC P r + leafS P r * T (leafB P r) ∧ (leafS P r ≠ 0 → leafB P r < 3)

lemma leafOf_of_inv {J : List ℕ} {X T y : ℕ → ℝ} {st : St} (hI : Inv J X T y [] st) :
    LeafOf X st.P := by
  refine ⟨T, fun r hr => ?_⟩
  have hne : pos st.P r ≠ 0 := fun h => by simpa using (hI.rem r hr).mpr h
  rcases hI.sem.1.1 r hr with h0 | ⟨h1, hx⟩ | ⟨h2, hx⟩
  · exact absurd h0 hne
  · refine ⟨?_, ?_⟩
    · simp only [leafC, leafS, nbeq, nmod, ndiv, cond_eq_ite, if_pos h1]
      rw [hx]
      first
        | (simp only [Int.ofNat_eq_natCast, Int.cast_natCast, Int.cast_sub, Int.cast_ofNat, Int.cast_zero,
            zero_mul, add_zero]; done)
        | (push_cast; ring_nf; done)
        | (norm_num; done)
        | (simp; done)
    · simp [leafS, nbeq, nmod, cond_eq_ite, h1]
  · have hb := hI.blk r hr h2
    have h1 : pos st.P r % 4 ≠ 1 := by omega
    refine ⟨?_, fun _ => ?_⟩
    · simp only [leafC, leafS, leafB, nbeq, nmod, cond_eq_ite, if_neg h1]
      rw [hx]
      split_ifs <;> push_cast <;> ring
    · simp only [leafB]; exact lt_of_lt_of_le hb.1 hI.len3

/-- **The search reaches a leaf containing `X`.** -/
theorem exists_leaf {J : List ℕ} {X : ℕ → ℝ} (hX : InSimp X) (hJ : ∀ j ∈ J, j < 4) :
    ∀ (rs : List ℕ) (st : St) (T y : ℕ → ℝ), Inv J X T y rs st → ∃ P ∈ leaves J rs st, LeafOf X P
  | [], st, T, y, hI => ⟨st.P, by simp [leaves], leafOf_of_inv hI⟩
  | r :: rs, st, T, y, hI => by
    obtain ⟨st', h1, T', y', h2⟩ := child_exists hX hI hJ
    obtain ⟨P, hP, hL⟩ := exists_leaf hX hJ rs st' T' y' h2
    exact ⟨P, by simp only [leaves, List.mem_flatMap]; exact ⟨st', h1, hP⟩, hL⟩

/-- **With the kernel checks, the leaf is kept.** -/
theorem exists_kept {J kept rs : List ℕ} {st : St} {X T y : ℕ → ℝ} (hX : InSimp X)
    (hJ : ∀ j ∈ J, j < 4) (hcov : Cov J kept rs st) (hI : Inv J X T y rs st) :
    ∃ P ∈ kept, LeafOf X P := by
  obtain ⟨P, hP, T', hL⟩ := exists_leaf hX hJ rs st T y hI
  rcases hcov P hP with h | ⟨c, hc⟩
  · exact ⟨P, h, T', hL⟩
  · exact (farkas_sound hc hX (fun r hr => (hL r hr).2) (fun r hr => (hL r hr).1)).elim

/-! ### The initial state -/

lemma omask_replicate (n : ℕ) : omask (List.replicate n 0) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [List.replicate_succ, omask, nbeq, nadd, nmul, cond_eq_ite, ih]

lemma pos_zero (r : ℕ) : pos 0 r = 0 := by simp [pos, ndiv, nmod]

theorem inv_init {K J : List ℕ} {X : ℕ → ℝ} (T y : ℕ → ℝ) (hJ3 : J.length ≤ 3)
    (hK : ∀ k ∈ K, k ≤ 2310)
    (hv : (([0, 3, 1, 2, 4, 5].map (val X) : List ℝ) : Multiset ℝ) =
      ((K : Multiset ℕ).map kval) + blocksM y (J.map (fun j => getL PBl j))) :
    Inv J X T y [0, 3, 1, 2, 4, 5] (init K J) := by
  have hP : (init K J).P = 0 := rfl
  have hopn : (init K J).opn = List.replicate J.length 0 := rfl
  have hrb : (init K J).rb = J.map (fun j => getL PBl j) := rfl
  refine ⟨⟨⟨fun r _ => ?_, fun r _ h => ?_⟩, fun b _ h => ?_⟩, by decide, ?_, fun r hr => ?_, ?_,
    by simp [hrb], by simp [hopn], hJ3, fun r _ h => ?_, fun b hb _ => ?_, fun b _ h => ?_,
    fun b e he => ?_, hK⟩
  · rw [hP, pos_zero]; exact Or.inl rfl
  · rw [hP, pos_zero] at h; simp at h
  · rw [hopn, omask_replicate] at h; simp at h
  · intro r hr; simp at hr; omega
  · rw [hP, pos_zero]; simp; omega
  · exact hv
  · rw [hP, pos_zero] at h; simp at h
  · rw [hrb, List.getD_eq_getElem _ _ (by simpa using hb), List.getElem_map, getL_eq,
      List.getD_eq_getElem _ _ hb]
  · rw [hopn] at h
    simp [List.getD_eq_getElem?_getD, List.getElem?_replicate] at h
    split_ifs at h <;> simp at h
  · rw [hrb] at he
    simp only [List.getD_eq_getElem?_getD, List.getElem?_map] at he
    cases hj : J[b]? with
    | none => simp [hj] at he
    | some j => simp only [hj, Option.map_some, Option.getD_some, getL_eq] at he; exact PBl_le j e he

end PolygonLines.S3
