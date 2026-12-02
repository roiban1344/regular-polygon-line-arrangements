import PolygonLines.Thirty
import Mathlib.Tactic.NormNum.Prime

/-!
# Theorem 3 of Poonen and Rubinstein: minimal relations of weight at most 12

Poonen and Rubinstein list the 107 minimal relations of weight at most `12` up to rotation (their
Table 1) and observe that all of them are obtained by recursive use of one construction. We state the
theorem in that form.

`Layer p ζ C S` says that `S` is `(R_p : T, …)` built from relations in a class `C`:
`S = ∑_{b<p} f_b ζ ^ b`, where each `f_b` is `{v}` or `-(T - {v})` for some `T ∈ C` containing `v`.
With all `f_b = {v}` this is the rotation `v R_p`. The classes
`Class6 ⊆ Class30 ⊆ Class210 ⊆ Class2310` are built from the `6`-th, `30`-th, `210`-th and `2310`-th
roots of unity by adding one prime at a time:

* `Class6`: rotations of `R_2` and `R_3`.
* `Class30`: `Class6`, and `(R_5 : T, …)` with `T ∈ Class6`.
* `Class210`: `Class30`, and `(R_7 : T, …)` with `T ∈ Class30`.
* `Class2310`: `Class210`, and `(R_11 : T, …)` with `T ∈ Class210`.

`table1`: every minimal relation of weight at most `12` among roots of unity is in `Class2310`.

The proof goes down one prime at a time (`class_step`). If a minimal relation among the `Np`-th roots
lies in one class `μ_N ζ_p ^ b`, a rotation puts it among the `N`-th roots. Otherwise Lemma 3
(`structure_of_minimal`) applies when the weight is less than `2p`, which holds for `p = 7, 11`. For
`p = 5` and weight 10 to 12 there is no such relation (`no_minimal_thirty`), and for `p = 3` Lemma 2
(`minimal_two_p`) applies. At the start, Mann's theorem rotates the relation among the `m`-th roots of
unity with `m` squarefree and all prime factors at most `12`, so that `m ∣ 2310`.

The explicit list of 107 relations is derived from this statement in `PolygonLines.Table107`
(`table107`). `proof/relations.py` compares the numbers of relations of each type with Table 1.
-/

namespace PolygonLines

open Finset

/-- `(R_p : T, …)` built from relations in `C`. -/
def Layer (p : ℕ) (ζ : ℂ) (C : Multiset ℂ → Prop) (S : Multiset ℂ) : Prop :=
  ∃ v : ℂ, ∃ f : ℕ → Multiset ℂ, S = ∑ b ∈ range p, (f b).map (· * ζ ^ b) ∧
    ∀ b ∈ range p, f b = {v} ∨ ∃ T, C T ∧ v ∈ T ∧ f b = (T.erase v).map Neg.neg

/-- Rotations of `R_2` and `R_3`, for a primitive sixth root `ω`. -/
def Class6 (ω : ℂ) (S : Multiset ℂ) : Prop :=
  (∃ u, S = {u, -u}) ∨ Layer 3 (ω ^ 2) (fun _ => False) S

/-- For a primitive 30th root `ω`. -/
def Class30 (ω : ℂ) (S : Multiset ℂ) : Prop :=
  Class6 (ω ^ 5) S ∨ Layer 5 (ω ^ 6) (Class6 (ω ^ 5)) S

/-- For a primitive 210th root `ω`. -/
def Class210 (ω : ℂ) (S : Multiset ℂ) : Prop :=
  Class30 (ω ^ 7) S ∨ Layer 7 (ω ^ 30) (Class30 (ω ^ 7)) S

/-- For a primitive 2310th root `ω`. -/
def Class2310 (ω : ℂ) (S : Multiset ℂ) : Prop :=
  Class210 (ω ^ 11) S ∨ Layer 11 (ω ^ 210) (Class210 (ω ^ 11)) S

/-! ### Rotations -/

/-- A class of multisets closed under rotation. -/
def RotInv (C : Multiset ℂ → Prop) : Prop := ∀ S, C S → ∀ w : ℂ, w ≠ 0 → C (S.map (· * w))

lemma map_finset_sum {ι : Type*} (s : Finset ι) (M : ι → Multiset ℂ) (g : ℂ → ℂ) :
    (∑ b ∈ s, M b).map g = ∑ b ∈ s, (M b).map g := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [sum_insert ha, sum_insert ha, Multiset.map_add, ih]

lemma Layer.rotInv {p : ℕ} {ζ : ℂ} {C : Multiset ℂ → Prop} (hC : RotInv C) :
    RotInv (Layer p ζ C) := by
  classical
  rintro S ⟨v, f, hSf, hf⟩ w hw
  have hinj : Function.Injective (· * w : ℂ → ℂ) := fun x y h => mul_right_cancel₀ hw h
  refine ⟨v * w, fun b => (f b).map (· * w), ?_, fun b hb => ?_⟩
  · rw [hSf, map_finset_sum]
    refine sum_congr rfl (fun b _ => ?_)
    rw [Multiset.map_map, Multiset.map_map]
    exact Multiset.map_congr rfl (fun x _ => by simp only [Function.comp_apply]; ring)
  · rcases hf b hb with h | ⟨T, hT, hvT, h⟩
    · left
      show (f b).map (· * w) = _
      rw [h]
      simp
    · right
      refine ⟨T.map (· * w), hC T hT w hw, Multiset.mem_map_of_mem _ hvT, ?_⟩
      show (f b).map (· * w) = _
      rw [h, ← Multiset.map_erase _ hinj, Multiset.map_map, Multiset.map_map]
      exact Multiset.map_congr rfl (fun x _ => by simp only [Function.comp_apply]; ring)

lemma Class6.rotInv (ω : ℂ) : RotInv (Class6 ω) := by
  rintro S (⟨u, rfl⟩ | h) w hw
  · left
    exact ⟨u * w, by simp [neg_mul]⟩
  · right
    exact Layer.rotInv (fun _ h => h.elim) S h w hw

lemma Class30.rotInv (ω : ℂ) : RotInv (Class30 ω) := by
  rintro S (h | h) w hw
  · exact Or.inl (Class6.rotInv _ S h w hw)
  · exact Or.inr (Layer.rotInv (Class6.rotInv _) S h w hw)

lemma Class210.rotInv (ω : ℂ) : RotInv (Class210 ω) := by
  rintro S (h | h) w hw
  · exact Or.inl (Class30.rotInv _ S h w hw)
  · exact Or.inr (Layer.rotInv (Class30.rotInv _) S h w hw)

lemma Class2310.rotInv (ω : ℂ) : RotInv (Class2310 ω) := by
  rintro S (h | h) w hw
  · exact Or.inl (Class210.rotInv _ S h w hw)
  · exact Or.inr (Layer.rotInv (Class210.rotInv _) S h w hw)

/-! ### The descent -/

/-- Minimal relations among the sixth roots of unity (Lemma 2 with `p = 3`). -/
theorem class6 {ω : ℂ} (hω : IsPrimitiveRoot ω 6) {S : Multiset ℂ} (hS : IsMinimal S)
    (hz : ∀ z ∈ S, z ^ 6 = 1) : Class6 ω S := by
  rcases minimal_two_p Nat.prime_three (by norm_num) (ω := ω) (by simpa using hω) hS
    (by simpa using hz) with ⟨u, h⟩ | ⟨u, h⟩
  · exact Or.inl ⟨u, h⟩
  · right
    refine ⟨u, fun _ => {u}, by rw [h, sum_singleton_map], fun b _ => Or.inl rfl⟩

/-- **One prime.** Minimal relations among the `Np`-th roots of unity are in `C` (after the relation
is rotated among the `N`-th roots) or are `(R_p : T, …)` with `T ∈ C`, provided that `C` contains the
minimal relations among the `N`-th roots and that Lemma 3 applies. -/
theorem class_step {N p : ℕ} (hp : p.Prime) (hN : 0 < N) (hpN : ¬p ∣ N) (hN2 : Even N) {ω : ℂ}
    (hω : IsPrimitiveRoot ω (N * p)) {C : Multiset ℂ → Prop} (hCr : RotInv C)
    (hC : ∀ T, IsMinimal T → (∀ z ∈ T, z ^ N = 1) → Multiset.card T ≤ 12 → C T)
    {S : Multiset ℂ} (hS : IsMinimal S) (hz : ∀ z ∈ S, z ^ (N * p) = 1)
    (hw : Multiset.card S ≤ 12)
    (hcard : ¬(∀ z ∈ S, ∀ w ∈ S, z ^ N = w ^ N) → Multiset.card S < 2 * p) :
    C S ∨ Layer p (ω ^ N) C S := by
  by_cases hcoset : ∀ z ∈ S, ∀ w ∈ S, z ^ N = w ^ N
  · left
    obtain ⟨z0, hz0⟩ := Multiset.exists_mem_of_ne_zero hS.1
    have hz00 : z0 ≠ 0 := by
      rintro rfl
      have := hz 0 hz0
      rw [zero_pow (Nat.mul_pos hN hp.pos).ne'] at this
      exact zero_ne_one this
    have hT := hC (S.map (· * z0⁻¹)) (hS.map_mul (inv_ne_zero hz00)) (fun z hz' => by
        obtain ⟨y, hy, rfl⟩ := Multiset.mem_map.mp hz'
        rw [mul_pow, inv_pow, hcoset y hy z0 hz0, mul_inv_cancel₀ (pow_ne_zero _ hz00)])
      (by rwa [Multiset.card_map])
    have := hCr _ hT z0 hz00
    rwa [map_mul_map_mul S (inv_mul_cancel₀ hz00)] at this
  · right
    obtain ⟨f, v, hvN, hSf, hf, hsumv, ⟨b0, hb0, hfv⟩, hmin⟩ :=
      structure_of_minimal hp hN hpN hω hS hz hcoset (hcard hcoset)
    refine ⟨v, f, hSf, fun b hb => Or.inr ⟨v ::ₘ (f b).map Neg.neg, ?_, Multiset.mem_cons_self _ _,
      ?_⟩⟩
    · refine hC _ (hmin b hb) (fun z hz' => ?_) ?_
      · rcases Multiset.mem_cons.mp hz' with rfl | h
        · exact hvN
        · obtain ⟨c, hc, rfl⟩ := Multiset.mem_map.mp h
          rw [hN2.neg_pow]
          exact hf b c hc
      · -- `card f_b + card f_{b0} ≤ card S`
        rw [Multiset.card_cons, Multiset.card_map]
        have hcS : Multiset.card S = ∑ b ∈ range p, Multiset.card (f b) := by
          rw [hSf, Multiset.card_sum]
          simp
        by_cases hbb : b = b0
        · rw [hbb, hfv, Multiset.card_singleton]
          omega
        · have hpair : Multiset.card (f b) + Multiset.card (f b0) ≤ Multiset.card S := by
            rw [hcS, ← sum_pair (f := fun x => Multiset.card (f x)) hbb]
            exact sum_le_sum_of_subset (by
              intro x hx
              simp only [mem_insert, mem_singleton] at hx
              rcases hx with rfl | rfl <;> assumption)
          rw [hfv, Multiset.card_singleton] at hpair
          omega
    · rw [Multiset.erase_cons_head, Multiset.map_map]
      conv_lhs => rw [← Multiset.map_id' (f b)]
      exact Multiset.map_congr rfl (fun x _ => by simp)

theorem class30 {ω : ℂ} (hω : IsPrimitiveRoot ω 30) {S : Multiset ℂ} (hS : IsMinimal S)
    (hz : ∀ z ∈ S, z ^ 30 = 1) (hw : Multiset.card S ≤ 12) : Class30 ω S := by
  have hω' : IsPrimitiveRoot ω (6 * 5) := hω
  have hε : IsPrimitiveRoot (ω ^ 5) 6 := hω.pow (by norm_num) (by norm_num)
  exact class_step Nat.prime_five (by norm_num) (by norm_num) (by decide) hω'
    (Class6.rotInv _) (fun T hT hTz _ => class6 hε hT hTz) hS hz hw
    (fun hc => by
      by_contra h
      exact no_minimal_thirty hω' hS hz hc (by omega) hw)

theorem class210 {ω : ℂ} (hω : IsPrimitiveRoot ω 210) {S : Multiset ℂ} (hS : IsMinimal S)
    (hz : ∀ z ∈ S, z ^ 210 = 1) (hw : Multiset.card S ≤ 12) : Class210 ω S := by
  have hω' : IsPrimitiveRoot ω (30 * 7) := hω
  have h30 : IsPrimitiveRoot (ω ^ 7) 30 := hω.pow (by norm_num) (by norm_num)
  exact class_step (by norm_num) (by norm_num) (by norm_num) (by decide) hω'
    (Class30.rotInv _) (fun T hT hTz hTw => class30 h30 hT hTz hTw) hS hz hw (fun _ => by omega)

theorem class2310 {ω : ℂ} (hω : IsPrimitiveRoot ω 2310) {S : Multiset ℂ} (hS : IsMinimal S)
    (hz : ∀ z ∈ S, z ^ 2310 = 1) (hw : Multiset.card S ≤ 12) : Class2310 ω S := by
  have hω' : IsPrimitiveRoot ω (210 * 11) := hω
  have h210 : IsPrimitiveRoot (ω ^ 11) 210 := hω.pow (by norm_num) (by norm_num)
  exact class_step (by norm_num) (by norm_num) (by norm_num) (by decide) hω'
    (Class210.rotInv _) (fun T hT hTz hTw => class210 h210 hT hTz hTw) hS hz hw
    (fun _ => by omega)

/-! ### From Mann's theorem to the 2310th roots of unity -/

/-- A squarefree number whose prime factors are at most `12` divides `2310 = 2 · 3 · 5 · 7 · 11`. -/
lemma dvd_2310 {m : ℕ} (hsq : Squarefree m) (hprimes : ∀ p, p.Prime → p ∣ m → p ≤ 12) :
    m ∣ 2310 := by
  rw [← Nat.prod_primeFactors_of_squarefree hsq]
  have hsub : m.primeFactors ⊆ {2, 3, 5, 7, 11} := by
    intro p hp
    have hpp := Nat.prime_of_mem_primeFactors hp
    have hle := hprimes p hpp (Nat.dvd_of_mem_primeFactors hp)
    have h2 := hpp.two_le
    interval_cases p <;> simp_all <;> norm_num at hpp
  calc ∏ p ∈ m.primeFactors, p ∣ ∏ p ∈ ({2, 3, 5, 7, 11} : Finset ℕ), p :=
        prod_dvd_prod_of_subset _ _ _ hsub
    _ = 2310 := by decide

/-- A minimal relation (as a multiset) gives a minimal relation in the sense of `mann`. -/
lemma isMinimalRelation_of_isMinimal {S : Multiset ℂ} (hS : IsMinimal S) :
    IsMinimalRelation S.toFinset (fun z => (S.count z : ℚ)) id := by
  classical
  have key : ∀ T ⊆ S.toFinset, ∑ i ∈ T, ((S.count i : ℚ) : ℂ) * id i =
      (S.filter (· ∈ T)).sum := by
    intro T hT
    have hTf : (S.filter (· ∈ T)).toFinset = T := by
      ext x
      simp only [Multiset.mem_toFinset, Multiset.mem_filter]
      exact ⟨fun h => h.2, fun h => ⟨Multiset.mem_toFinset.mp (hT h), h⟩⟩
    rw [Finset.sum_multiset_count (S.filter (· ∈ T)), hTf]
    refine sum_congr rfl (fun x hx => ?_)
    rw [Multiset.count_filter_of_pos hx, nsmul_eq_mul]
    simp
  refine ⟨?_, fun T hT hne h0 => ?_⟩
  · rw [key _ subset_rfl, Multiset.filter_eq_self.mpr (fun x hx => Multiset.mem_toFinset.mpr hx)]
    exact hS.2.1
  · rw [key T hT] at h0
    rcases hS.2.2 _ (Multiset.filter_le _ _) h0 with h | h
    · obtain ⟨t, ht⟩ := hne
      have : t ∈ S.filter (· ∈ T) :=
        Multiset.mem_filter.mpr ⟨Multiset.mem_toFinset.mp (hT ht), ht⟩
      rw [h] at this
      simp at this
    · refine Finset.Subset.antisymm hT (fun x hx => ?_)
      have : x ∈ S.filter (· ∈ T) := by rw [h]; exact Multiset.mem_toFinset.mp hx
      exact (Multiset.mem_filter.mp this).2

/-- Roots of unity have a common order. -/
lemma exists_common_order {S : Multiset ℂ} (h : ∀ z ∈ S, ∃ n, 0 < n ∧ z ^ n = 1) :
    ∃ M, 0 < M ∧ ∀ z ∈ S, z ^ M = 1 := by
  classical
  have : ∀ z : ℂ, ∃ n : ℕ, 0 < n ∧ (z ∈ S → z ^ n = 1) := by
    intro z
    by_cases hz : z ∈ S
    · obtain ⟨n, hn, hzn⟩ := h z hz
      exact ⟨n, hn, fun _ => hzn⟩
    · exact ⟨1, one_pos, fun h' => absurd h' hz⟩
  choose n hn hzn using this
  refine ⟨∏ z ∈ S.toFinset, n z, prod_pos (fun z _ => hn z), fun z hz => ?_⟩
  obtain ⟨k, hk⟩ := Finset.dvd_prod_of_mem n (Multiset.mem_toFinset.mpr hz)
  rw [hk, pow_mul, hzn z hz, one_pow]

/-- **Theorem 3 of Poonen and Rubinstein.** Every minimal relation of weight at most `12` among roots
of unity is obtained by the construction `(R_p : T, …)`, used recursively with the primes
`3, 5, 7, 11` (and `R_2`). -/
theorem table1 {ω : ℂ} (hω : IsPrimitiveRoot ω 2310) {S : Multiset ℂ} (hS : IsMinimal S)
    (hroot : ∀ z ∈ S, ∃ n, 0 < n ∧ z ^ n = 1) (hw : Multiset.card S ≤ 12) : Class2310 ω S := by
  classical
  obtain ⟨M, hM, hzM⟩ := exists_common_order hroot
  obtain ⟨m, -, hsq, hprimes, hzm⟩ := mann M hM (S := S.toFinset) (c := fun z => (S.count z : ℚ))
    (z := id) (fun z hz => hzM z (Multiset.mem_toFinset.mp hz)) (isMinimalRelation_of_isMinimal hS)
  have hm : m ∣ 2310 := dvd_2310 hsq (fun p hp hpm =>
    (hprimes p hp hpm).trans ((Multiset.toFinset_card_le S).trans hw))
  obtain ⟨z0, hz0⟩ := Multiset.exists_mem_of_ne_zero hS.1
  have hz00 : z0 ≠ 0 := by
    rintro rfl
    have := hzM 0 hz0
    rw [zero_pow hM.ne'] at this
    exact zero_ne_one this
  have hT := class2310 hω (hS.map_mul (inv_ne_zero hz00)) (fun z hz => by
      obtain ⟨y, hy, rfl⟩ := Multiset.mem_map.mp hz
      obtain ⟨k, hk⟩ := hm
      have := hzm y (Multiset.mem_toFinset.mpr hy) z0 (Multiset.mem_toFinset.mpr hz0)
      simp only [id] at this
      rw [hk, pow_mul, mul_pow, inv_pow, this, mul_inv_cancel₀ (pow_ne_zero _ hz00), one_pow])
    (by rwa [Multiset.card_map])
  have := Class2310.rotInv ω _ hT z0 hz00
  rwa [map_mul_map_mul S (inv_mul_cancel₀ hz00)] at this

end PolygonLines
