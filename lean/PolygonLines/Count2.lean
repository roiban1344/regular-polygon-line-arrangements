import PolygonLines.Count3
import PolygonLines.FlatParam
import PolygonLines.UnionCount

/-!
# Counting the nested pairs of lines that meet

A nested pair `(0, v₀), (u₁, v₁)` is the strictly increasing triple of positions `p = (u₁, v₁, v₀)` in
`(0, n)` (`Lam 3 n`). Its two lines meet iff they are not parallel (`p₀ + p₁ ≠ p₂`). So
`#Lset n 2 = #Lam 3 n - E(p₀ + p₁ = p₂)` (`card_Lset2`), and `#Lam d n = C(n - 1, d)` (`card_Lam`).
-/

namespace PolygonLines.S3

open PolygonLines Finset

/-- The positions of a pair. -/
def pos2 (u₁ v₁ v₀ : ℕ) : Fin 3 → ℤ := ![u₁, v₁, v₀]

lemma nested2_iff {n : ℕ} {u v : Fin 2 → ℕ} :
    Nested n 2 u v ↔ u 0 = 0 ∧ u 0 < u 1 ∧ u 1 < v 1 ∧ v 1 < v 0 ∧ v 0 < n := by
  constructor
  · intro h
    exact ⟨h.zero 0 rfl, h.mono (by decide), h.lt 1 1, h.anti (by decide), h.ltn 0⟩
  · rintro ⟨h0, h1, h2, h3, h4⟩
    refine ⟨fun a b hab => ?_, fun a b hab => ?_, fun s t => ?_, fun t => ?_, fun t ht => ?_⟩
    · fin_cases a <;> fin_cases b <;> simp [Fin.lt_def] at hab ⊢ <;> omega
    · fin_cases a <;> fin_cases b <;> simp [Fin.lt_def] at hab ⊢ <;> omega
    · fin_cases s <;> fin_cases t <;> simp <;> omega
    · fin_cases t <;> simp <;> omega
    · have : t = 0 := Fin.ext ht
      subst this; exact h0

/-- **The lines of a nested pair meet iff they are not parallel.** -/
theorem concL2_iff {n : ℕ} {u v : Fin 2 → ℕ} (h : Nested n 2 u v) : ConcL n 2 u v ↔ u 1 + v 1 ≠ v 0 := by
  have h0 : u 0 = 0 := h.zero 0 rfl
  have a1 : u 0 < u 1 := h.mono (by decide)
  have a3 : u 1 < v 1 := h.lt 1 1
  have a5 : v 1 < v 0 := h.anti (by decide)
  have a6 : v 0 < n := h.ltn 0
  rw [concL_iff h le_rfl]
  simp only [Fin.zero_eta, Fin.mk_one, h0]
  rw [notPar_iff (by omega) a5 a6]
  constructor
  · exact fun hh => hh.1
  · intro hnp
    refine ⟨hnp, fun t => ?_⟩
    have vi := fun a b (ha : a < n) (hb : b < n) (hab : a ≠ b) => vertex_injective ha hb hab
    have hpar : NotPar n 0 (v 0) (u 1) (v 1) := (notPar_iff (by omega) a5 a6).mpr hnp
    obtain ⟨z, hz0, hz1⟩ := (exists_mem_inter_iff (norm_vertex _) (norm_vertex _) (norm_vertex _)
      (norm_vertex _) (vi 0 (v 0) (by omega) a6 (by omega)) (vi (u 1) (v 1) (by omega) (by omega) (by omega))
      (fun hh => absurd hh.1 (vi _ _ (by omega) (by omega) (by omega)))
      (fun hh => absurd hh.1 (vi _ _ (by omega) (by omega) (by omega)))).mpr hpar
    refine ⟨z, hz0, hz1, ?_⟩
    fin_cases t
    · simpa [h0, L] using hz0
    · simpa [L] using hz1

/-- **`#Lset n 2` as a count of lattice points.** -/
theorem card_Lset2 {n : ℕ} (hn : 0 < n) :
    (Lset n 2).card = ((Lam 3 n).filter (fun p => p 0 + p 1 ≠ p 2)).card := by
  classical
  apply Finset.card_bij (fun uv _ => pos2 (uv.1 1) (uv.2 1) (uv.2 0))
  · intro uv huv
    simp only [Lset, mem_filter, mem_univ, true_and] at huv
    obtain ⟨hN, hC⟩ := huv
    have hN' := nested2_iff.mp hN
    rw [concL2_iff hN] at hC
    simp only [Lam, mem_filter, Fintype.mem_piFinset, Finset.mem_Ioo]
    refine ⟨⟨fun k => ?_, ?_⟩, ?_⟩
    · fin_cases k <;> simp [pos2] <;> omega
    · rw [Fin.strictMono_iff_lt_succ]; intro i; fin_cases i <;> simp [pos2] <;> omega
    · simp [pos2]; omega
  · intro a ha b hb hab
    simp only [Lset, mem_filter, mem_univ, true_and] at ha hb
    have ha' := nested2_iff.mp ha.1
    have hb' := nested2_iff.mp hb.1
    have e : ∀ k, pos2 (a.1 1) (a.2 1) (a.2 0) k = pos2 (b.1 1) (b.2 1) (b.2 0) k := fun k => congrFun hab k
    have e0 := e 0; have e1 := e 1; have e2 := e 2
    simp only [pos2] at e0 e1 e2
    simp at e0 e1 e2
    apply Prod.ext <;> funext t <;> apply Fin.ext <;> fin_cases t <;> simp <;> omega
  · intro p hp
    simp only [Lam, mem_filter, Fintype.mem_piFinset, Finset.mem_Ioo] at hp
    obtain ⟨⟨hb, hm⟩, hc⟩ := hp
    rw [Fin.strictMono_iff_lt_succ] at hm
    have m0 := hm 0; have m1 := hm 1
    simp at m0 m1
    have b0 := hb 0; have b1 := hb 1; have b2 := hb 2
    let u : Fin 2 → Fin n := ![⟨0, hn⟩, ⟨(p 0).toNat, by omega⟩]
    let v : Fin 2 → Fin n := ![⟨(p 2).toNat, by omega⟩, ⟨(p 1).toNat, by omega⟩]
    have hpe : pos2 ((u 1 : Fin n) : ℕ) (v 1) (v 0) = p := by
      funext k; fin_cases k <;> simp [pos2, u, v] <;> omega
    have hN : Nested n 2 (fun t => (u t : ℕ)) (fun t => (v t : ℕ)) := by
      rw [nested2_iff]; simp [u, v]; omega
    refine ⟨(u, v), ?_, hpe⟩
    simp only [Lset, mem_filter, mem_univ, true_and]
    refine ⟨hN, ?_⟩
    rw [concL2_iff hN]
    simp [u, v]; omega

/-- **`#Lam d n = C(n - 1, d)`.** -/
theorem card_Lam (d n : ℕ) : (Lam d n).card = (n - 1).choose d := by
  classical
  have hI : (Finset.Ioo (0 : ℤ) n).card = n - 1 := by simp
  rw [← hI, ← Finset.card_powersetCard]
  apply Finset.card_bij (fun p _ => Finset.univ.image p)
  · intro p hp
    simp only [Lam, mem_filter, Fintype.mem_piFinset] at hp
    rw [Finset.mem_powersetCard]
    refine ⟨fun x hx => ?_, ?_⟩
    · obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hx; exact hp.1 i
    · rw [Finset.card_image_of_injective _ hp.2.injective]; simp
  · intro p hp q hq hpq
    simp only [Lam, mem_filter] at hp hq
    have : Set.range p = Set.range q := by
      have := congrArg (fun s : Finset ℤ => (s : Set ℤ)) hpq
      simpa using this
    exact (hp.2.range_inj hq.2).mp this
  · intro S hS
    rw [Finset.mem_powersetCard] at hS
    refine ⟨fun i => S.orderEmbOfFin hS.2 i, ?_, ?_⟩
    · simp only [Lam, mem_filter, Fintype.mem_piFinset]
      exact ⟨fun i => hS.1 (S.orderEmbOfFin_mem hS.2 i), (S.orderEmbOfFin hS.2).strictMono⟩
    · ext x
      simp only [Finset.mem_image, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨i, rfl⟩; exact S.orderEmbOfFin_mem hS.2 i
      · intro hx
        have : x ∈ Set.range (S.orderEmbOfFin hS.2) := by rw [Finset.range_orderEmbOfFin]; exact hx
        exact this

/-- The parallel row `p₀ + p₁ - p₂ = 0`. -/
def H2row : List ℤ := [1, 1, -1, 0]

/-- **The number of nested pairs that meet.** -/
theorem card_Lset2_eq {n : ℕ} (hn : 0 < n) :
    ((Lset n 2).card : ℤ) = ((n - 1).choose 3 : ℕ) - FL.E 3 [H2row] n := by
  classical
  rw [card_Lset2 hn, ← card_Lam 3 n]
  have := Finset.card_filter_add_card_filter_not (s := Lam 3 n) (p := fun p => p 0 + p 1 ≠ p 2)
  have e : ((Lam 3 n).filter (fun p => ¬ (p 0 + p 1 ≠ p 2))).card = FL.E 3 [H2row] n := by
    unfold FL.E
    apply FL.card_filter_congr'
    intro p _
    simp only [FL.OnFlat, List.mem_singleton, forall_eq, H2row, FL.pn, ne_eq, not_not]
    simp [FL.dot, List.ofFn_succ]
    omega
  rw [← e, ← this]
  push_cast
  ring

end PolygonLines.S3
