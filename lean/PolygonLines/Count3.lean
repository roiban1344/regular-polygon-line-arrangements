import PolygonLines.Flat3
import PolygonLines.Count

/-!
# Counting the nested triples of concurrent lines

A nested triple `(0, v₀), (u₁, v₁), (u₂, v₂)` is the strictly increasing sequence of positions
`p = (u₁, u₂, v₂, v₁, v₀)` in `(0, n)` (`Lam 5 n`). The triple is concurrent iff its outer lines are not
parallel (`p₀ + p₃ ≠ p₄`) and `p` satisfies the equations of a kept leaf, multiplied by `n`
(`OnLeafP`). So `#Lset n 3` is a count of lattice points (`card_Lset3`).
-/

namespace PolygonLines.S3

open PolygonLines Finset

/-- Strictly increasing positions in `(0, n)`. -/
def Lam (d n : ℕ) : Finset (Fin d → ℤ) :=
  (Fintype.piFinset fun _ => Finset.Ioo (0 : ℤ) n).filter (fun p => StrictMono p)

/-- The numbers `m_r` of the triple with positions `p = (u₁, u₂, v₂, v₁, v₀)`. -/
def mP (p : Fin 5 → ℤ) (r : ℕ) : ℤ :=
  match r with
  | 0 => (p 1 + p 2) - (p 0 + p 3) - p 4
  | 1 => (p 1 + p 2) - (p 0 + p 3) + p 4
  | 2 => p 4 - (p 1 + p 2) + (p 0 - p 3)
  | 3 => p 4 - (p 1 + p 2) - (p 0 - p 3)
  | 4 => (p 0 + p 3) - p 4 + (p 1 - p 2)
  | _ => (p 0 + p 3) - p 4 - (p 1 - p 2)

/-- An equation of a leaf, multiplied by `n`, at the positions `p`. -/
def RowOK (e : List ℤ × ℤ) (p : Fin 5 → ℤ) (n : ℕ) : Prop :=
  ∑ r ∈ Finset.range 6, e.1.getD r 0 * (4620 * mP p r) = e.2 * n

/-- `p` lies on the leaf `P`. -/
def OnLeafP (P : ℕ) (p : Fin 5 → ℤ) (n : ℕ) : Prop := ∀ e ∈ leafEqs P, RowOK e p n

/-- The positions of a triple. -/
def posOf (u₁ u₂ v₂ v₁ v₀ : ℕ) : Fin 5 → ℤ := ![u₁, u₂, v₂, v₁, v₀]

lemma Xof_eq {n : ℕ} (u₁ u₂ v₂ v₁ v₀ : ℕ) (r : ℕ) (hr : r < 6) :
    Xof n 0 v₀ u₁ v₁ u₂ v₂ r = 4620 * (mP (posOf u₁ u₂ v₂ v₁ v₀) r : ℝ) / n := by
  unfold Xof
  interval_cases r <;> simp [mVec, mP, posOf] <;> ring

lemma dot6_Xof {n : ℕ} (hn : 0 < n) (e : List ℤ × ℤ) (u₁ u₂ v₂ v₁ v₀ : ℕ) :
    dot6 e.1 (Xof n 0 v₀ u₁ v₁ u₂ v₂) = e.2 ↔ RowOK e (posOf u₁ u₂ v₂ v₁ v₀) n := by
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  unfold dot6 RowOK
  rw [Finset.sum_congr rfl (fun r hr => by rw [Xof_eq u₁ u₂ v₂ v₁ v₀ r (Finset.mem_range.mp hr)])]
  rw [← Int.cast_inj (α := ℝ)]
  push_cast
  rw [show ∑ r ∈ Finset.range 6, (e.1.getD r 0 : ℝ) * (4620 * (mP (posOf u₁ u₂ v₂ v₁ v₀) r : ℝ) / n) =
      (∑ r ∈ Finset.range 6, (e.1.getD r 0 : ℝ) * (4620 * (mP (posOf u₁ u₂ v₂ v₁ v₀) r : ℝ))) / n by
    rw [Finset.sum_div]; congr 1; ext r; ring]
  rw [div_eq_iff hn']

/-- **The pieces in integer form.** -/
theorem onPiece_iff {n : ℕ} (hn : 0 < n) (u₁ u₂ v₂ v₁ v₀ : ℕ) :
    OnPiece (Xof n 0 v₀ u₁ v₁ u₂ v₂) ↔
      ∃ x ∈ keptAll, ∃ P ∈ x.2, OnLeafP P (posOf u₁ u₂ v₂ v₁ v₀) n := by
  unfold OnPiece OnLeafP
  apply exists_congr; intro x; apply and_congr_right; intro _
  apply exists_congr; intro P; apply and_congr_right; intro _
  rw [show (∃ T : ℕ → ℝ, ∀ r < 6, Xof n 0 v₀ u₁ v₁ u₂ v₂ r = leafX P T r) ↔
      (∃ T : ℕ → ℝ, ∀ r < 6, Xof n 0 v₀ u₁ v₁ u₂ v₂ r = leafC P r + leafS P r * T (leafB P r)) from
    Iff.rfl, exists_T_iff]
  exact forall₂_congr (fun e _ => dot6_Xof hn e u₁ u₂ v₂ v₁ v₀)

lemma vertex_zero' (n : ℕ) : vertex n 0 = 1 := by simp [vertex]

lemma notPar_iff {n u₁ v₁ v₀ : ℕ} (h1 : u₁ < v₁) (h2 : v₁ < v₀) (h3 : v₀ < n) :
    NotPar n 0 v₀ u₁ v₁ ↔ u₁ + v₁ ≠ v₀ := by
  have hn : 0 < n := by omega
  unfold NotPar
  rw [← vertex_add_mod hn, ← vertex_add_mod hn, zero_add, Nat.mod_eq_of_lt h3]
  constructor
  · intro h he; apply h; rw [he, Nat.mod_eq_of_lt h3]
  · intro h he
    rcases Nat.lt_or_ge (u₁ + v₁) n with k | k
    · rw [Nat.mod_eq_of_lt k] at he
      exact vertex_injective h3 k (Ne.symm h) he
    · rw [Nat.mod_eq_sub_mod k, Nat.mod_eq_of_lt (by omega)] at he
      exact vertex_injective h3 (by omega) (by omega) he

/-- **Three lines of a nested triple are concurrent iff not parallel and on a kept piece.** -/
theorem concL3_iff {n : ℕ} {u v : Fin 3 → ℕ} (h : Nested n 3 u v) :
    ConcL n 3 u v ↔ u 1 + v 1 ≠ v 0 ∧
      ∃ x ∈ keptAll, ∃ P ∈ x.2, OnLeafP P (posOf (u 1) (u 2) (v 2) (v 1) (v 0)) n := by
  have h0 : u 0 = 0 := h.zero 0 rfl
  have a1 : u 0 < u 1 := h.mono (by decide)
  have a2 : u 1 < u 2 := h.mono (by decide)
  have a3 : u 2 < v 2 := h.lt 2 2
  have a4 : v 2 < v 1 := h.anti (by decide)
  have a5 : v 1 < v 0 := h.anti (by decide)
  have a6 : v 0 < n := h.ltn 0
  have hn : 0 < n := by omega
  rw [concL_iff h (by norm_num)]
  simp only [Fin.zero_eta, Fin.mk_one, h0]
  rw [notPar_iff (by omega) a5 a6, ← onPiece_iff hn]
  have key := fun hp => concurrent_iff_piece (n := n) (by omega) a2 a3 a4 a5 a6 hp
  constructor
  · rintro ⟨hnp, hall⟩
    exact ⟨hnp, (key hnp).mp (hall 2)⟩
  · rintro ⟨hnp, hp⟩
    obtain ⟨z, hz1, hz2, hz3⟩ := (key hnp).mpr hp
    refine ⟨hnp, fun t => ⟨z, hz1, hz2, ?_⟩⟩
    fin_cases t
    · simpa [h0, L] using hz1
    · simpa [L] using hz2
    · simpa [L] using hz3

/-- The condition on the positions of a concurrent nested triple. -/
def Conc3 (n : ℕ) (p : Fin 5 → ℤ) : Prop :=
  p 0 + p 3 ≠ p 4 ∧ ∃ x ∈ keptAll, ∃ P ∈ x.2, OnLeafP P p n

lemma strictMono5 {p : Fin 5 → ℤ} : StrictMono p ↔ p 0 < p 1 ∧ p 1 < p 2 ∧ p 2 < p 3 ∧ p 3 < p 4 := by
  rw [Fin.strictMono_iff_lt_succ]
  constructor
  · intro h; exact ⟨h 0, h 1, h 2, h 3⟩
  · rintro ⟨h0, h1, h2, h3⟩ i; fin_cases i <;> assumption

lemma nested3_iff {n : ℕ} {u v : Fin 3 → ℕ} :
    Nested n 3 u v ↔ u 0 = 0 ∧ u 0 < u 1 ∧ u 1 < u 2 ∧ u 2 < v 2 ∧ v 2 < v 1 ∧ v 1 < v 0 ∧ v 0 < n := by
  constructor
  · intro h
    exact ⟨h.zero 0 rfl, h.mono (by decide), h.mono (by decide), h.lt 2 2, h.anti (by decide),
      h.anti (by decide), h.ltn 0⟩
  · rintro ⟨h0, h1, h2, h3, h4, h5, h6⟩
    have hu : ∀ a b : Fin 3, a < b → u a < u b := by
      intro a b hab; fin_cases a <;> fin_cases b <;> simp [Fin.lt_def] at hab ⊢ <;> omega
    have hv : ∀ a b : Fin 3, a < b → v b < v a := by
      intro a b hab; fin_cases a <;> fin_cases b <;> simp [Fin.lt_def] at hab ⊢ <;> omega
    refine ⟨fun a b hab => hu a b hab, fun a b hab => hv a b hab, fun s t => ?_, fun t => ?_,
      fun t ht => ?_⟩
    · fin_cases s <;> fin_cases t <;> simp <;> omega
    · fin_cases t <;> simp <;> omega
    · have : t = 0 := Fin.ext ht
      subst this; exact h0

/-- **`#Lset n 3` as a count of lattice points.** -/
theorem card_Lset3 {n : ℕ} (hn : 0 < n) :
    (Lset n 3).card = (by classical exact ((Lam 5 n).filter (Conc3 n)).card) := by
  classical
  apply Finset.card_bij (fun uv _ => posOf (uv.1 1) (uv.1 2) (uv.2 2) (uv.2 1) (uv.2 0))
  · intro uv huv
    simp only [Lset, mem_filter, mem_univ, true_and] at huv
    obtain ⟨hN, hC⟩ := huv
    have hN' := nested3_iff.mp hN
    rw [concL3_iff hN] at hC
    simp only [Lam, mem_filter, Fintype.mem_piFinset, Finset.mem_Ioo]
    refine ⟨⟨fun k => ?_, ?_⟩, ?_⟩
    · fin_cases k <;> simp [posOf] <;> omega
    · rw [strictMono5]; simp [posOf]; omega
    · refine ⟨?_, hC.2⟩
      simp only [posOf]; simp; omega
  · intro a ha b hb hab
    simp only [Lset, mem_filter, mem_univ, true_and] at ha hb
    have ha' := nested3_iff.mp ha.1
    have hb' := nested3_iff.mp hb.1
    have e : ∀ k, posOf (a.1 1) (a.1 2) (a.2 2) (a.2 1) (a.2 0) k = posOf (b.1 1) (b.1 2) (b.2 2) (b.2 1) (b.2 0) k :=
      fun k => congrFun hab k
    have e0 := e 0; have e1 := e 1; have e2 := e 2; have e3 := e 3; have e4 := e 4
    simp only [posOf] at e0 e1 e2 e3 e4
    simp at e0 e1 e2 e3 e4
    apply Prod.ext <;> funext t <;> apply Fin.ext <;> fin_cases t <;> simp <;> omega
  · intro p hp
    simp only [Lam, mem_filter, Fintype.mem_piFinset, Finset.mem_Ioo] at hp
    obtain ⟨⟨hb, hm⟩, hc⟩ := hp
    rw [strictMono5] at hm
    have b0 := hb 0; have b1 := hb 1; have b2 := hb 2; have b3 := hb 3; have b4 := hb 4
    let u : Fin 3 → Fin n := ![⟨0, hn⟩, ⟨(p 0).toNat, by omega⟩, ⟨(p 1).toNat, by omega⟩]
    let v : Fin 3 → Fin n := ![⟨(p 4).toNat, by omega⟩, ⟨(p 3).toNat, by omega⟩, ⟨(p 2).toNat, by omega⟩]
    have hpe : posOf ((u 1 : Fin n) : ℕ) (u 2) (v 2) (v 1) (v 0) = p := by
      funext k; fin_cases k <;> simp [posOf, u, v] <;> omega
    have hN : Nested n 3 (fun t => (u t : ℕ)) (fun t => (v t : ℕ)) := by
      rw [nested3_iff]; simp [u, v]; omega
    refine ⟨(u, v), ?_, hpe⟩
    simp only [Lset, mem_filter, mem_univ, true_and]
    refine ⟨hN, ?_⟩
    rw [concL3_iff hN]
    rw [hpe]
    refine ⟨?_, hc.2⟩
    have := hc.1
    simp [u, v]; omega

end PolygonLines.S3
