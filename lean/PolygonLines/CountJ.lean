import PolygonLines.Count3
import PolygonLines.Lift

/-!
# Counting the nested lists of `j` concurrent lines

A nested list `(0, v₀), (u₁, v₁), …, (u_{j-1}, v_{j-1})` is the strictly increasing sequence of
positions `p = (u₁, …, u_{j-1}, v_{j-1}, …, v₁, v₀)` in `(0, n)` (`Lam (2j - 1) n`). Its lines are
concurrent iff for every `t = 2, …, j - 1` the triple `0, 1, t` is (`Conc3` of the positions
`ψ_t p = (u₁, u_t, v_t, v₁, v₀)`). So `#Lset n j` is a count of lattice points (`card_LsetJ`).
-/

namespace PolygonLines.S3

open PolygonLines Finset FL

/-- The positions of a nested list. -/
def posJ (j : ℕ) (u v : ℕ → ℕ) : Fin (2 * j - 1) → ℤ :=
  fun k => if (k : ℕ) < j - 1 then (u (k + 1) : ℤ) else (v (2 * j - 2 - k) : ℤ)

/-- `ψ_t`: the positions `u₁, u_t, v_t, v₁, v₀`. -/
def sigPt (j t : ℕ) (i : ℕ) : ℕ := [0, t - 1, 2 * j - 2 - t, 2 * j - 3, 2 * j - 2].getD i 0

lemma sigPt_lt {j t : ℕ} (hj : 3 ≤ j) (htj : t < j) : ∀ i < 5, sigPt j t i < 2 * j - 1 := by
  intro i hi; interval_cases i <;> simp [sigPt] <;> omega

/-- The condition on the positions of a concurrent nested list. -/
def CondJ (n j : ℕ) (p : Fin (2 * j - 1) → ℤ) : Prop :=
  ∀ t, 2 ≤ t → t < j → Conc3 n (selT 5 (sigPt j t) p)

/-- Extend a function on `Fin j` by `0`. -/
def ext {j n : ℕ} (u : Fin j → Fin n) (t : ℕ) : ℕ := if h : t < j then (u ⟨t, h⟩ : ℕ) else 0

lemma selT_posJ {j t : ℕ} (hj : 3 ≤ j) (ht2 : 2 ≤ t) (htj : t < j) (u v : ℕ → ℕ) :
    selT 5 (sigPt j t) (posJ j u v) = posOf (u 1) (u t) (v t) (v 1) (v 0) := by
  funext i
  unfold selT
  rw [dif_pos (sigPt_lt hj htj i i.isLt)]
  unfold posJ
  fin_cases i
  · show (if 0 < j - 1 then (u (0 + 1) : ℤ) else (v (2 * j - 2 - 0) : ℤ)) = (u 1 : ℤ)
    rw [if_pos (by omega)]
  · show (if t - 1 < j - 1 then (u (t - 1 + 1) : ℤ) else (v (2 * j - 2 - (t - 1)) : ℤ)) = (u t : ℤ)
    rw [if_pos (by omega), show t - 1 + 1 = t by omega]
  · show (if 2 * j - 2 - t < j - 1 then (u (2 * j - 2 - t + 1) : ℤ) else (v (2 * j - 2 - (2 * j - 2 - t)) : ℤ)) =
      (v t : ℤ)
    rw [if_neg (by omega), show 2 * j - 2 - (2 * j - 2 - t) = t by omega]
  · show (if 2 * j - 3 < j - 1 then (u (2 * j - 3 + 1) : ℤ) else (v (2 * j - 2 - (2 * j - 3)) : ℤ)) = (v 1 : ℤ)
    rw [if_neg (by omega), show 2 * j - 2 - (2 * j - 3) = 1 by omega]
  · show (if 2 * j - 2 < j - 1 then (u (2 * j - 2 + 1) : ℤ) else (v (2 * j - 2 - (2 * j - 2)) : ℤ)) = (v 0 : ℤ)
    rw [if_neg (by omega), show 2 * j - 2 - (2 * j - 2) = 0 by omega]

/-- **The lines of a nested list are concurrent iff every triple `0, 1, t` is.** -/
theorem concLJ_iff {n j : ℕ} (hj : 3 ≤ j) {u v : Fin j → ℕ} (h : Nested n j u v) :
    ConcL n j u v ↔ ∀ t : Fin j, 2 ≤ (t : ℕ) →
      Conc3 n (posOf (u ⟨1, by omega⟩) (u t) (v t) (v ⟨1, by omega⟩) (v ⟨0, by omega⟩)) := by
  set t0 : Fin j := ⟨0, by omega⟩
  set t1 : Fin j := ⟨1, by omega⟩
  set t2 : Fin j := ⟨2, by omega⟩
  have h0 : u t0 = 0 := h.zero t0 rfl
  have a1 : u t0 < u t1 := h.mono (by simp [t0, t1, Fin.lt_def])
  have a5 : v t1 < v t0 := h.anti (by simp [t0, t1, Fin.lt_def])
  have a6 : v t0 < n := h.ltn t0
  have a3 : u t1 < v t1 := h.lt t1 t1
  have hn : 0 < n := by omega
  have key : ∀ t : Fin j, 2 ≤ (t : ℕ) → u t1 + v t1 ≠ v t0 →
      ((∃ z, z ∈ L n (u t0) (v t0) ∧ z ∈ L n (u t1) (v t1) ∧ z ∈ L n (u t) (v t)) ↔
        Conc3 n (posOf (u t1) (u t) (v t) (v t1) (v t0))) := by
    intro t ht hnp
    have b2 : u t1 < u t := h.mono (by simp [t1, Fin.lt_def]; omega)
    have b3 : u t < v t := h.lt t t
    have b4 : v t < v t1 := h.anti (by simp [t1, Fin.lt_def]; omega)
    have := concurrent_iff_piece (n := n) (by omega) b2 b3 b4 a5 a6 hnp
    rw [onPiece_iff hn] at this
    unfold Conc3
    simp only [L, h0]
    rw [this]
    have hp : (posOf (u t1) (u t) (v t) (v t1) (v t0)) 0 + (posOf (u t1) (u t) (v t) (v t1) (v t0)) 3 ≠
        (posOf (u t1) (u t) (v t) (v t1) (v t0)) 4 := by
      simp only [posOf]; simp; exact_mod_cast hnp
    exact ⟨fun h' => ⟨hp, h'⟩, fun h' => h'.2⟩
  rw [concL_iff h (by omega)]
  simp only [show (⟨0, by omega⟩ : Fin j) = t0 from rfl, show (⟨1, by omega⟩ : Fin j) = t1 from rfl, h0]
  rw [show NotPar n 0 (v t0) (u t1) (v t1) ↔ u t1 + v t1 ≠ v t0 from notPar_iff (by omega) a5 a6]
  constructor
  · rintro ⟨hnp, hall⟩ t ht
    have := hall t
    rw [← h0] at this
    exact (key t ht hnp).mp this
  · intro hall
    have hc2 := hall t2 (by simp [t2])
    have hnp : u t1 + v t1 ≠ v t0 := by
      have := hc2.1; simp [posOf] at this; omega
    refine ⟨hnp, fun t => ?_⟩
    obtain ⟨z, hz0, hz1, -⟩ := (key t2 (by simp [t2]) hnp).mpr hc2
    by_cases ht : 2 ≤ (t : ℕ)
    · have := (key t ht hnp).mpr (hall t ht)
      rw [h0] at this
      exact this
    · rw [h0] at hz0
      refine ⟨z, hz0, hz1, ?_⟩
      have : t = t0 ∨ t = t1 := by
        have h01 : (t : ℕ) = 0 ∨ (t : ℕ) = 1 := by omega
        rcases h01 with e | e
        · left; exact Fin.ext e
        · right; exact Fin.ext e
      rcases this with rfl | rfl
      · rw [h0]; exact hz0
      · exact hz1

lemma nested_iff {n j : ℕ} (hj : 2 ≤ j) {u v : Fin j → ℕ} :
    Nested n j u v ↔ u ⟨0, by omega⟩ = 0 ∧ (∀ s t : Fin j, s < t → u s < u t) ∧
      (∀ s t : Fin j, s < t → v t < v s) ∧ u ⟨j - 1, by omega⟩ < v ⟨j - 1, by omega⟩ ∧ v ⟨0, by omega⟩ < n := by
  constructor
  · intro h
    exact ⟨h.zero _ rfl, fun s t hst => h.mono hst, fun s t hst => h.anti hst, h.lt _ _, h.ltn _⟩
  · rintro ⟨h0, hu, hv, hm, hn⟩
    refine ⟨fun s t hst => hu s t hst, fun s t hst => hv s t hst, fun s t => ?_, fun t => ?_, fun t ht => ?_⟩
    · have e1 : u s ≤ u ⟨j - 1, by omega⟩ := by
        rcases eq_or_lt_of_le (show (s : ℕ) ≤ j - 1 by omega) with e | e
        · exact le_of_eq (congrArg u (Fin.ext e))
        · exact (hu _ _ (by simp [Fin.lt_def]; omega)).le
      have e2 : v ⟨j - 1, by omega⟩ ≤ v t := by
        rcases eq_or_lt_of_le (show (t : ℕ) ≤ j - 1 by omega) with e | e
        · exact le_of_eq (congrArg v (Fin.ext e)).symm
        · exact (hv _ _ (by simp [Fin.lt_def]; omega)).le
      omega
    · rcases Nat.eq_zero_or_pos (t : ℕ) with e | e
      · rw [show t = ⟨0, by omega⟩ from Fin.ext e]; exact hn
      · have := hv ⟨0, by omega⟩ t (by simp [Fin.lt_def]; omega); omega
    · rw [show t = ⟨0, by omega⟩ from Fin.ext ht]; exact h0

lemma posJ_lam' {n j : ℕ} (hj : 3 ≤ j) {U V : ℕ → ℕ} (h0 : U 0 = 0)
    (hU : ∀ a b, a < b → b < j → U a < U b) (hV : ∀ a b, a < b → b < j → V b < V a)
    (hm : U (j - 1) < V (j - 1)) (hn : V 0 < n) : posJ j U V ∈ Lam (2 * j - 1) n := by
  simp only [Lam, mem_filter, Fintype.mem_piFinset, Finset.mem_Ioo]
  have U_pos : ∀ k, 0 < k → k < j → 0 < U k := fun k hk hkj => by have := hU 0 k hk hkj; omega
  have U_lt : ∀ k, k < j → U k ≤ U (j - 1) := fun k hkj => by
    rcases Nat.lt_or_ge k (j - 1) with h | h
    · exact (hU k (j - 1) h (by omega)).le
    · rw [show k = j - 1 by omega]
  have V_ge : ∀ k, k < j → V (j - 1) ≤ V k := fun k hkj => by
    rcases Nat.lt_or_ge k (j - 1) with h | h
    · exact (hV k (j - 1) h (by omega)).le
    · rw [show k = j - 1 by omega]
  have V_lt : ∀ k, k < j → V k ≤ V 0 := fun k hkj => by
    rcases Nat.eq_zero_or_pos k with h | h
    · rw [h]
    · exact (hV 0 k h hkj).le
  refine ⟨fun k => ?_, fun a b hab => ?_⟩
  · have hk := k.isLt
    unfold posJ
    split_ifs with h
    · have := U_pos ((k : ℕ) + 1) (by omega) (by omega)
      have := U_lt ((k : ℕ) + 1) (by omega)
      have := V_lt (j - 1) (by omega)
      constructor <;> push_cast <;> omega
    · have := V_ge (2 * j - 2 - k) (by omega)
      have := V_lt (2 * j - 2 - k) (by omega)
      have := U_pos (j - 1) (by omega) (by omega)
      constructor <;> push_cast <;> omega
  · have hab' : (a : ℕ) < b := hab
    have hb := b.isLt
    unfold posJ
    split_ifs with ha hb'
    · exact_mod_cast hU _ _ (by omega) (by omega)
    · have := U_lt ((a : ℕ) + 1) (by omega)
      have := V_ge (2 * j - 2 - b) (by omega)
      push_cast; omega
    · omega
    · exact_mod_cast hV _ _ (by omega) (by omega)

lemma posJ_lam {n j : ℕ} (hj : 3 ≤ j) {u v : Fin j → ℕ} (h : Nested n j u v) :
    posJ j (fun t => if ht : t < j then u ⟨t, ht⟩ else 0) (fun t => if ht : t < j then v ⟨t, ht⟩ else 0) ∈
      Lam (2 * j - 1) n := by
  apply posJ_lam' hj
  · simp only [dif_pos (show 0 < j by omega)]; exact h.zero _ rfl
  · intro a b hab hb
    simp only [dif_pos hb, dif_pos (show a < j by omega)]
    exact h.mono (Fin.mk_lt_mk.mpr hab)
  · intro a b hab hb
    simp only [dif_pos hb, dif_pos (show a < j by omega)]
    exact h.anti (Fin.mk_lt_mk.mpr hab)
  · simp only [dif_pos (show j - 1 < j by omega)]; exact h.lt _ _
  · simp only [dif_pos (show 0 < j by omega)]; exact h.ltn _

lemma posJ_u {j : ℕ} (U V : ℕ → ℕ) {k : ℕ} (hk : k < j - 1) (hk' : k < 2 * j - 1) :
    posJ j U V ⟨k, hk'⟩ = U (k + 1) := by
  simp only [posJ, if_pos hk]

lemma posJ_v {j : ℕ} (U V : ℕ → ℕ) {t : ℕ} (ht : t < j) (ht' : 2 * j - 2 - t < 2 * j - 1) :
    posJ j U V ⟨2 * j - 2 - t, ht'⟩ = V t := by
  simp only [posJ, if_neg (show ¬ (2 * j - 2 - t < j - 1) by omega), show 2 * j - 2 - (2 * j - 2 - t) = t by omega]

lemma ext_fin {j n : ℕ} (u : Fin j → Fin n) (t : Fin j) : ext u t = (u t : ℕ) := by
  simp [ext, t.isLt]

/-- The value of positions at `k` (`0` outside). -/
def pg {d : ℕ} (p : Fin d → ℤ) (k : ℕ) : ℤ := if h : k < d then p ⟨k, h⟩ else 0

/-- **`#Lset n j` as a count of lattice points.** -/
theorem card_LsetJ {n j : ℕ} (hj : 3 ≤ j) (hn : 0 < n) :
    (Lset n j).card = (by classical exact ((Lam (2 * j - 1) n).filter (CondJ n j)).card) := by
  classical
  apply Finset.card_bij (fun uv _ => posJ j (ext uv.1) (ext uv.2))
  · intro uv huv
    simp only [Lset, mem_filter, mem_univ, true_and] at huv
    obtain ⟨hN, hC⟩ := huv
    rw [concLJ_iff hj hN] at hC
    refine mem_filter.mpr ⟨?_, ?_⟩
    · have := posJ_lam hj hN
      convert this using 2 <;> funext t <;> simp [ext]
    · intro t ht2 htj
      rw [selT_posJ hj ht2 htj]
      have := hC ⟨t, htj⟩ ht2
      simpa [ext, htj, show 1 < j by omega, show 0 < j by omega] using this
  · intro a ha b hb hab
    simp only [Lset, mem_filter, mem_univ, true_and] at ha hb
    have ha0 := ha.1.zero ⟨0, by omega⟩ rfl
    have hb0 := hb.1.zero ⟨0, by omega⟩ rfl
    have e : ∀ k : Fin (2 * j - 1), posJ j (ext a.1) (ext a.2) k = posJ j (ext b.1) (ext b.2) k :=
      fun k => congrFun hab k
    apply Prod.ext <;> funext t <;> apply Fin.ext
    · rcases Nat.eq_zero_or_pos (t : ℕ) with h | h
      · have : t = ⟨0, by omega⟩ := Fin.ext h
        rw [this]; (try simp only at ha0 hb0); omega
      · have := e ⟨(t : ℕ) - 1, by omega⟩
        rw [posJ_u _ _ (by omega), posJ_u _ _ (by omega), show (t : ℕ) - 1 + 1 = t by omega, ext_fin, ext_fin] at this
        exact_mod_cast this
    · have := e ⟨2 * j - 2 - (t : ℕ), by omega⟩
      rw [posJ_v _ _ t.isLt, posJ_v _ _ t.isLt, ext_fin, ext_fin] at this
      exact_mod_cast this
  · intro p hp
    simp only [mem_filter] at hp
    obtain ⟨hpL, hc⟩ := hp
    have hpL' := hpL
    simp only [Lam, mem_filter, Fintype.mem_piFinset, Finset.mem_Ioo] at hpL'
    obtain ⟨hb, hm⟩ := hpL'
    have gb : ∀ k, k < 2 * j - 1 → 0 < pg p k ∧ pg p k < n := fun k hk => by
      simp only [pg, dif_pos hk]; exact hb ⟨k, hk⟩
    have gm : ∀ x y, x < y → y < 2 * j - 1 → pg p x < pg p y := fun x y hxy hy => by
      simp only [pg, dif_pos hy, dif_pos (show x < 2 * j - 1 by omega)]
      exact hm (show (⟨x, _⟩ : Fin (2 * j - 1)) < ⟨y, hy⟩ from Fin.mk_lt_mk.mpr hxy)
    let U : ℕ → ℕ := fun t => if t = 0 then 0 else (pg p (t - 1)).toNat
    let V : ℕ → ℕ := fun t => (pg p (2 * j - 2 - t)).toNat
    have hUn : ∀ t, t < j → U t < n := fun t ht => by
      simp only [U]; split_ifs
      · exact hn
      · have := gb (t - 1) (by omega); omega
    have hVn : ∀ t, t < j → V t < n := fun t ht => by
      simp only [V]; have := gb (2 * j - 2 - t) (by omega); omega
    let u : Fin j → Fin n := fun t => ⟨U t, hUn t t.isLt⟩
    let v : Fin j → Fin n := fun t => ⟨V t, hVn t t.isLt⟩
    have hpe : posJ j (ext u) (ext v) = p := by
      funext k
      have hk := k.isLt
      have := gb k hk
      rcases Nat.lt_or_ge (k : ℕ) (j - 1) with h | h
      · rw [show k = ⟨(k : ℕ), hk⟩ from rfl, posJ_u _ _ h hk]
        simp only [ext, dif_pos (show (k : ℕ) + 1 < j by omega), u, U, show (k : ℕ) + 1 ≠ 0 by omega, if_false,
          show (k : ℕ) + 1 - 1 = k by omega]
        simp only [pg, dif_pos hk] at this ⊢; omega
      · have e2 : (k : ℕ) = 2 * j - 2 - (2 * j - 2 - k) := by omega
        rw [show k = ⟨2 * j - 2 - (2 * j - 2 - (k : ℕ)), by omega⟩ from Fin.ext e2,
          posJ_v _ _ (show 2 * j - 2 - (k : ℕ) < j by omega)]
        simp only [ext, dif_pos (show 2 * j - 2 - (k : ℕ) < j by omega), v, V]
        have e3 : pg p (2 * j - 2 - (2 * j - 2 - (k : ℕ))) = p k := by
          simp only [pg, dif_pos (show 2 * j - 2 - (2 * j - 2 - (k : ℕ)) < 2 * j - 1 by omega)]
          congr 1; exact Fin.ext e2.symm
        rw [e3, Int.toNat_of_nonneg (hb k).1.le]
        congr 1; exact Fin.ext e2
    have hN : Nested n j (fun t => (u t : ℕ)) (fun t => (v t : ℕ)) := by
      rw [nested_iff (by omega)]
      refine ⟨by simp [u, U], fun s t hst => ?_, fun s t hst => ?_, ?_, ?_⟩
      · have hst' : (s : ℕ) < t := hst
        have ht := t.isLt
        simp only [u, U]
        rw [if_neg (show (t : ℕ) ≠ 0 by omega)]
        split_ifs with h1
        · have := gb ((t : ℕ) - 1) (by omega); omega
        · have := gm ((s : ℕ) - 1) ((t : ℕ) - 1) (by omega) (by omega)
          have := gb ((s : ℕ) - 1) (by omega)
          omega
      · have hst' : (s : ℕ) < t := hst
        have ht := t.isLt
        simp only [v, V]
        have := gm (2 * j - 2 - (t : ℕ)) (2 * j - 2 - (s : ℕ)) (by omega) (by omega)
        have := gb (2 * j - 2 - (t : ℕ)) (by omega)
        omega
      · simp only [u, v, U, V, if_neg (show j - 1 ≠ 0 by omega)]
        have := gm (j - 1 - 1) (2 * j - 2 - (j - 1)) (by omega) (by omega)
        have := gb (j - 1 - 1) (by omega)
        omega
      · simp only [v, V]
        have := gb (2 * j - 2 - 0) (by omega)
        omega
    refine ⟨(u, v), ?_, hpe⟩
    simp only [Lset, mem_filter, mem_univ, true_and]
    refine ⟨hN, ?_⟩
    rw [concLJ_iff hj hN]
    intro t ht
    have := hc t ht t.isLt
    rw [← hpe, selT_posJ hj ht t.isLt] at this
    simpa [ext, t.isLt, show 1 < j by omega, show 0 < j by omega] using this

end PolygonLines.S3
