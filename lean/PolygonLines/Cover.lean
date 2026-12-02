import PolygonLines.UnionCount

/-!
# The cover of a union off `H`

The closure elements and the isolated points of a union, without those inside `H` (`covOf`), cover the
union at the positions off `H` (`cov_iff`).
-/

namespace PolygonLines.FL

/-- The closure elements and isolated points not inside `H` (by the counting data). -/
def covOf (u : UnionData) (es is : List CntEntry) : List (List (List ℤ)) :=
  (u.C.zip es).filterMap (fun x => if x.2.kind = 1 then none else some x.1.rows) ++
  (u.iso.zip is).filterMap (fun x => if x.2.kind = 1 then none else some (pointRows u.d x.1.1 x.1.2.1))

/-- **The cover.** -/
theorem cov_iff {u : UnionData} {es is : List CntEntry} {Hrow : List ℤ} {inU : ℕ → (Fin u.d → ℤ) → Prop}
    (HM : MobiusData u.d u.W u.C.length (leB u.C) (fun j => u.coef.getD j 0) u.Q u.iso.length inU)
    (hE : checkElems u = true) (hI : ∀ q < u.iso.length, checkIso u q (q + 1) = true)
    (hesl : es.length = u.C.length) (hisl : is.length = u.iso.length)
    (hC : ∀ i < u.C.length, checkCnt u.d Hrow (u.C.getD i CElem.dflt) (u.coef.getD i 0) (es.getD i default) = true)
    (hQ : ∀ q < u.iso.length, checkCntIso u.d Hrow (u.iso.getD q ([], 1, 0, [])) (is.getD q default) = true)
    (hH : Hrow.length = u.d + 1)
    {n : ℕ} (hn : 0 < n) {p : Fin u.d → ℤ} (hp : p ∈ S3.Lam u.d n) (hoff : ¬ OnFlat [Hrow] n p) :
    inU n p ↔ ∃ F ∈ covOf u es is, OnFlat F n p := by
  rw [HM.hU n p hp]
  unfold covOf
  constructor
  · rintro (⟨i, hi, hon⟩ | ⟨q, hq, hon⟩)
    · have hi' : i < es.length := hesl ▸ hi
      by_cases hk : (es.getD i default).kind = 1
      · exfalso
        have hc := hC i hi
        unfold checkCnt at hc
        rw [if_neg (by omega), if_pos hk] at hc
        exact hoff (sub_sound (elemOK (hd := hE) hi).wf hc hon)
      · refine ⟨u.W i, List.mem_append_left _ ?_, hon⟩
        rw [List.mem_filterMap]
        refine ⟨(u.C[i], es[i]), ?_, ?_⟩
        · rw [List.mem_iff_getElem]; exact ⟨i, by simp [hi, hi'], by simp⟩
        · rw [List.getD_eq_getElem _ _ hi'] at hk
          simp [hk, UnionData.W, List.getElem?_eq_getElem hi]
    · have hq' : q < is.length := hisl ▸ hq
      by_cases hk : (is.getD q default).kind = 1
      · exfalso
        have hc := hQ q hq
        unfold checkCntIso at hc
        rw [if_pos hk] at hc
        simp only [beq_iff_eq] at hc
        obtain ⟨hgd, hl, -⟩ := iso_facts hI hq
        have hr := resid_of_point hgd hl hon hH
        rw [hc, mul_zero] at hr
        apply hoff
        intro r hr'
        simp only [List.mem_singleton] at hr'; subst hr'
        rcases mul_eq_zero.mp hr with h | h
        · exact absurd (by exact_mod_cast h) hgd
        · exact h
      · refine ⟨u.Q q, List.mem_append_right _ ?_, hon⟩
        rw [List.mem_filterMap]
        refine ⟨(u.iso[q], is[q]), ?_, ?_⟩
        · rw [List.mem_iff_getElem]; exact ⟨q, by simp [hq, hq'], by simp⟩
        · rw [List.getD_eq_getElem _ _ hq'] at hk
          simp [hk, UnionData.Q, List.getElem?_eq_getElem hq]
  · rintro ⟨F, hF, hon⟩
    rcases List.mem_append.mp hF with hF | hF
    · obtain ⟨x, hx, hxF⟩ := List.mem_filterMap.mp hF
      split_ifs at hxF
      obtain ⟨i, hi, hxi⟩ := List.getElem_of_mem hx
      simp only [List.length_zip, lt_min_iff] at hi
      have : F = u.W i := by
        rw [← Option.some.inj hxF, ← hxi]; simp [UnionData.W, List.getElem?_eq_getElem hi.1]
      exact Or.inl ⟨i, hi.1, this ▸ hon⟩
    · obtain ⟨x, hx, hxF⟩ := List.mem_filterMap.mp hF
      split_ifs at hxF
      obtain ⟨q, hq, hxq⟩ := List.getElem_of_mem hx
      simp only [List.length_zip, lt_min_iff] at hq
      have : F = u.Q q := by
        rw [← Option.some.inj hxF, ← hxq]; simp [UnionData.Q, List.getElem?_eq_getElem hq.1]
      exact Or.inr ⟨q, hq.1, this ▸ hon⟩

end PolygonLines.FL
