import PolygonLines.UnionCount

/-!
# Rows through a selection of coordinates

For a map `σ` from `{0, …, m-1}` to `{0, …, d-1}`, a row on `m` coordinates (and `n`) lifts to a row on `d`
coordinates (`liftSel`), and `p` lies on the lifted row iff `p ∘ σ` lies on the row (`dot_liftSel`).
-/

namespace PolygonLines.FL

/-- `p ∘ σ` (`0` outside the range). -/
def selT {d : ℕ} (m : ℕ) (σ : ℕ → ℕ) (p : Fin d → ℤ) : Fin m → ℤ :=
  fun i => if h : σ i < d then p ⟨σ i, h⟩ else 0

/-- The row `r` (on `m` coordinates and `n`) lifted through `σ` to `d` coordinates. -/
def liftSel (d m : ℕ) (σ : ℕ → ℕ) (r : List ℤ) : List ℤ :=
  (List.range (d + 1)).map (fun k => if k = d then r.getD m 0 else
    ((List.range m).map (fun i => if σ i = k then r.getD i 0 else 0)).sum)

lemma list_sum_range' (m : ℕ) (f : ℕ → ℤ) : ((List.range m).map f).sum = ∑ j ∈ Finset.range m, f j := by
  induction m with
  | zero => simp
  | succ m ih => rw [List.range_succ, List.map_append, List.sum_append, ih, Finset.sum_range_succ]; simp

lemma row_eq_map {r : List ℤ} {m : ℕ} (hr : r.length = m + 1) :
    r = (List.range (m + 1)).map (fun i => r.getD i 0) := by
  apply List.ext_getElem (by simp [hr])
  intro i h1 h2
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h1]

/-- **The residual of a lifted row.** -/
theorem dot_liftSel {d m : ℕ} {σ : ℕ → ℕ} (hσ : ∀ i < m, σ i < d) {r : List ℤ} (hr : r.length = m + 1)
    (p : Fin d → ℤ) (n : ℕ) : dot (liftSel d m σ r) (pn p n) = dot r (pn (selT m σ p) n) := by
  unfold liftSel
  rw [dot_map_range, if_pos rfl]
  conv_rhs => rw [row_eq_map hr, dot_map_range]
  congr 1
  · have e1 : ∀ k : Fin d, (if (k : ℕ) = d then r.getD m 0 else
        ((List.range m).map (fun i => if σ i = k then r.getD i 0 else 0)).sum) * p k =
        ∑ i ∈ Finset.range m, (if σ i = k then r.getD i 0 * p k else 0) := by
      intro k
      rw [if_neg (by have := k.isLt; omega), list_sum_range', Finset.sum_mul]
      apply Finset.sum_congr rfl; intro i _; split_ifs <;> simp
    rw [Finset.sum_congr rfl (fun k _ => e1 k), Finset.sum_comm]
    rw [Finset.sum_fin_eq_sum_range]
    apply Finset.sum_congr rfl
    intro i hi
    have hi' := Finset.mem_range.mp hi
    rw [dif_pos hi']
    simp only [selT, dif_pos (hσ i hi')]
    rw [Finset.sum_eq_single ⟨σ i, hσ i hi'⟩]
    · simp
    · intro k _ hk
      rw [if_neg]; intro h; apply hk; ext; exact h.symm
    · simp

lemma onFlat_liftSel {d m : ℕ} {σ : ℕ → ℕ} (hσ : ∀ i < m, σ i < d) {A : List (List ℤ)} (hA : Wf (m + 1) A)
    (n : ℕ) (p : Fin d → ℤ) : OnFlat (A.map (liftSel d m σ)) n p ↔ OnFlat A n (selT m σ p) := by
  unfold OnFlat
  constructor
  · intro h r hr
    rw [← dot_liftSel hσ (hA r hr)]
    exact h _ (List.mem_map_of_mem hr)
  · intro h r hr
    obtain ⟨r', hr', rfl⟩ := List.mem_map.mp hr
    rw [dot_liftSel hσ (hA r' hr')]
    exact h r' hr'

lemma wf_liftSel (d m : ℕ) (σ : ℕ → ℕ) (A : List (List ℤ)) : Wf (d + 1) (A.map (liftSel d m σ)) := by
  intro r hr
  obtain ⟨r', _, rfl⟩ := List.mem_map.mp hr
  simp [liftSel]

/-- A strictly increasing selection keeps the positions in the open simplex. -/
lemma selT_lam {d m : ℕ} {σ : ℕ → ℕ} (hσ : ∀ i < m, σ i < d) (hmono : ∀ i j, i < j → j < m → σ i < σ j)
    {n : ℕ} {p : Fin d → ℤ} (hp : p ∈ S3.Lam d n) : selT m σ p ∈ S3.Lam m n := by
  simp only [S3.Lam, Finset.mem_filter, Fintype.mem_piFinset] at hp ⊢
  refine ⟨fun i => ?_, fun i j hij => ?_⟩
  · simp only [selT, dif_pos (hσ i i.isLt)]; exact hp.1 _
  · simp only [selT, dif_pos (hσ i i.isLt), dif_pos (hσ j j.isLt)]
    exact hp.2 (show (⟨σ i, _⟩ : Fin d) < ⟨σ j, _⟩ from hmono i j hij j.isLt)

end PolygonLines.FL
