import PolygonLines.Table1
import PolygonLines.Lists

/-!
# From the construction to explicit lists of exponents

`table1` describes the minimal relations of weight at most `12` by the construction
`(R_p : T, …)`. To use the classification, for instance to find the relations stable under complex
conjugation, we need the relations as explicit lists. This file provides the tools to obtain such a
list from the construction with computations that the kernel can check.

A list `R` of natural numbers and a root of unity `ω` give the multiset `toC u ω R = {u ω ^ e : e ∈ R}`
(the relation with exponents `R`, rotated by `u`). For one prime `p` (`layer_enum`): if every relation
of the class `C` of weight at most `12` is a rotation of a list in `L` with respect to `ω ^ p`, then
every `S` with `Layer p (ω ^ N) C S` and weight at most `12` is a rotation of a list in
`gen M N p (derived M N p _ L)`, with respect to `ω` (`M = N p`). Here

* `derived` lists the possible parts `-(T - {v})`, each rotated so that `v = 1`, together with `{1}`;
* `choices` lists the ways to choose one part for each of the `p` classes with total weight at most
  `12`;
* `combine` puts the chosen parts into the classes `ω ^ (N b)`, `b < p`.

The lists produced this way repeat relations up to rotation. A *certificate* (`certCheck`) records,
for each list, a list of a shorter table and a rotation that turns one into the other.
-/

namespace PolygonLines

open Finset

lemma ins_perm (a : ℕ) (l : List ℕ) : List.Perm (ins a l) (a :: l) := by
  induction l with
  | nil => simp [ins]
  | cons b l ih =>
    unfold ins
    split_ifs
    · exact List.Perm.refl _
    · exact (List.Perm.cons b ih).trans (List.Perm.swap a b l)

lemma isort_perm (l : List ℕ) : List.Perm (isort l) l := by
  induction l with
  | nil => simp [isort]
  | cons a l ih => exact (ins_perm a _).trans (ih.cons a)

lemma mem_dedupL {a : List ℕ} : ∀ {l : List (List ℕ)}, a ∈ l → a ∈ dedupL l
  | b :: l, h => by
    unfold dedupL
    split_ifs with hb
    · rcases List.mem_cons.mp h with rfl | h
      · exact mem_dedupL (List.contains_iff_mem.mp hb)
      · exact mem_dedupL h
    · rcases List.mem_cons.mp h with rfl | h
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (mem_dedupL h)

lemma mem_choices (D : List (List ℕ)) : ∀ (ds : List (List ℕ)) (B : ℕ),
    (∀ d ∈ ds, d ∈ D ∧ 1 ≤ d.length) → (ds.map List.length).sum ≤ B → ds ∈ choices D ds.length B
  | [], B, _, _ => by simp [choices]
  | d :: ds, B, h, hB => by
    have hds : ds.length ≤ (ds.map List.length).sum := by
      have := List.length_le_sum_of_one_le (ds.map List.length) (by
        intro i hi
        obtain ⟨d', hd', rfl⟩ := List.mem_map.mp hi
        exact (h d' (List.mem_cons_of_mem _ hd')).2)
      simpa using this
    simp only [List.map_cons, List.sum_cons] at hB
    simp only [List.length_cons, choices, List.mem_flatMap]
    refine ⟨d, (h d List.mem_cons_self).1, ?_⟩
    simp only [show d.length + ds.length ≤ B from by omega, ↓reduceIte]
    exact List.mem_map.mpr ⟨ds, mem_choices D ds _
      (fun d hd => h d (List.mem_cons_of_mem _ hd)) (by omega), rfl⟩

/-! ### Lists of exponents as multisets of complex numbers -/

/-- The multiset `{u ω ^ e : e ∈ R}`. -/
def toC (u ω : ℂ) (R : List ℕ) : Multiset ℂ := (R : Multiset ℕ).map (fun e => u * ω ^ e)

variable {u v ω : ℂ}

@[simp] lemma card_toC (R : List ℕ) : Multiset.card (toC u ω R) = R.length := by
  simp [toC]

lemma toC_perm {R R' : List ℕ} (h : List.Perm R R') : toC u ω R = toC u ω R' := by
  unfold toC
  rw [Multiset.coe_eq_coe.mpr h]

@[simp] lemma toC_isort (R : List ℕ) : toC u ω (isort R) = toC u ω R := toC_perm (isort_perm R)

@[simp] lemma toC_append (R R' : List ℕ) : toC u ω (R ++ R') = toC u ω R + toC u ω R' := by
  simp [toC]

lemma pow_mod_of_pow_eq_one {M : ℕ} (hω : ω ^ M = 1) (n : ℕ) : ω ^ (n % M) = ω ^ n := by
  conv_rhs => rw [← Nat.mod_add_div n M, pow_add, pow_mul, hω, one_pow, mul_one]

lemma toC_map {M : ℕ} (hω : ω ^ M = 1) (R : List ℕ) (f : ℕ → ℕ) :
    toC u ω (R.map (fun e => f e % M)) = (R : Multiset ℕ).map (fun e => u * ω ^ f e) := by
  unfold toC
  rw [← Multiset.map_coe, Multiset.map_map]
  exact Multiset.map_congr rfl (fun e _ => by simp [pow_mod_of_pow_eq_one hω])

lemma toC_lift (p : ℕ) (R : List ℕ) : toC u (ω ^ p) R = toC u ω (R.map (p * ·)) := by
  unfold toC
  rw [← Multiset.map_coe, Multiset.map_map]
  exact Multiset.map_congr rfl (fun e _ => by simp [pow_mul])

lemma toC_rotEq {M : ℕ} (hω : ω ^ M = 1) {R R' : List ℕ} {t : ℕ} (h : rotEq M R R' t = true) :
    toC u ω R' = toC (u * ω ^ t) ω R := by
  unfold rotEq at h
  rw [beq_iff_eq] at h
  rw [← h, toC_isort, toC_map hω]
  unfold toC
  exact Multiset.map_congr rfl (fun e _ => by rw [pow_add]; ring)

lemma certCheck_spec {M : ℕ} (hω : ω ^ M = 1) {L : List (List ℕ)} :
    ∀ {G : List (List ℕ)} {c : List (ℕ × ℕ)}, certCheck M L G c = true →
    ∀ R ∈ G, ∃ R' ∈ L, ∃ t : ℕ, ∀ u : ℂ, toC u ω R = toC (u * ω ^ t) ω R'
  | [], [], _ => by simp
  | R :: G, (i, t) :: c, h => by
    simp only [certCheck, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨hi, hrot⟩, hrest⟩ := h
    intro R₀ hR₀
    rcases List.mem_cons.mp hR₀ with rfl | hR₀
    · refine ⟨L.getD i [], ?_, t, fun u => toC_rotEq hω hrot⟩
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
      exact List.getElem_mem hi
    · exact certCheck_spec hω hrest R₀ hR₀
  | [], _ :: _, h => by simp [certCheck] at h
  | _ :: _, [], h => by simp [certCheck] at h

/-- The relations listed in `G` are rotations of relations listed in `L`. -/
lemma exists_of_certCheck {M : ℕ} (hω : ω ^ M = 1) {L G : List (List ℕ)} {c : List (ℕ × ℕ)}
    (h : certCheck M L G c = true) {S : Multiset ℂ} (hS : ∃ R ∈ G, ∃ u, S = toC u ω R) :
    ∃ R ∈ L, ∃ u, S = toC u ω R := by
  obtain ⟨R, hR, u, rfl⟩ := hS
  obtain ⟨R', hR', t, ht⟩ := certCheck_spec hω h R hR
  exact ⟨R', hR', u * ω ^ t, ht u⟩

lemma toC_flatMap_range {M N : ℕ} (hω : ω ^ M = 1) (d : ℕ → List ℕ) (n : ℕ) :
    toC v ω ((List.range n).flatMap (fun b => (d b).map (fun x => (x + N * b) % M))) =
      ∑ b ∈ range n, (toC v ω (d b)).map (· * ω ^ (N * b)) := by
  induction n with
  | zero => simp [toC]
  | succ n ih =>
    rw [List.range_succ, List.flatMap_append, List.flatMap_singleton, toC_append, ih,
      sum_range_succ, toC_map hω]
    congr 1
    unfold toC
    rw [Multiset.map_map]
    exact Multiset.map_congr rfl (fun e _ => by simp [pow_add]; ring)

/-- The part `-(T - {v})`. -/
lemma dpart_spec {M N p : ℕ} (hM : N * p = M) (hω1 : ω ^ M = 1) (hneg : ω ^ (M / 2) = -1)
    {R : List ℕ} (hR : ∀ e ∈ R, e < N) {e0 : ℕ} (he0 : e0 ∈ R) :
    ((toC u (ω ^ p) R).erase (u * (ω ^ p) ^ e0)).map Neg.neg =
      toC (u * (ω ^ p) ^ e0) ω (dpart M N p R e0) := by
  classical
  unfold dpart
  rw [toC_isort, toC_map hω1, toC, Multiset.map_erase_of_mem _ _ (Multiset.mem_coe.mpr he0) |>.symm,
    Multiset.coe_erase, Multiset.map_map]
  refine Multiset.map_congr rfl (fun e he => ?_)
  have he : e < N := hR e (List.mem_of_mem_erase (Multiset.mem_coe.mp he))
  have he0' : e0 < N := hR e0 he0
  have h1 : p * e0 + (p * (e + N - e0) + M / 2) = p * e + M + M / 2 := by
    rw [← hM]
    have : e + N - e0 + e0 = e + N := Nat.sub_add_cancel (by omega)
    nlinarith [this]
  simp only [Function.comp_apply]
  rw [mul_assoc, ← pow_mul ω p e0, ← pow_add, h1, pow_add, pow_add, hω1, hneg]
  ring

/-- **One prime, explicitly.** -/
theorem layer_enum {M N p : ℕ} (hM : N * p = M) (hp : 2 ≤ p) (hω1 : ω ^ M = 1)
    (hneg : ω ^ (M / 2) = -1) {C : Multiset ℂ → Prop} {L : List (List ℕ)}
    (hL : ∀ R ∈ L, 2 ≤ R.length ∧ ∀ e ∈ R, e < N)
    (hC : ∀ T, C T → Multiset.card T ≤ 12 → ∃ R ∈ L, ∃ u, T = toC u (ω ^ p) R)
    {S : Multiset ℂ} (hS : Layer p (ω ^ N) C S) (hw : Multiset.card S ≤ 12) :
    ∃ R ∈ gen M N p (derived M N p (12 - (p - 1)) L), ∃ v, S = toC v ω R := by
  classical
  obtain ⟨v, f, hSf, hf⟩ := hS
  -- every class is nonempty
  have hcard1 : ∀ b ∈ range p, 1 ≤ Multiset.card (f b) := by
    intro b hb
    rcases hf b hb with h | ⟨T, hT, hvT, h⟩
    · simp [h]
    · rw [h, Multiset.card_map, Multiset.card_erase_of_mem hvT]
      by_cases hT12 : Multiset.card T ≤ 12
      · obtain ⟨R, hR, u, rfl⟩ := hC T hT hT12
        have := (hL R hR).1
        have := card_toC (u := u) (ω := ω ^ p) R
        rw [Nat.pred_eq_sub_one]
        omega
      · rw [Nat.pred_eq_sub_one]
        omega
  have hcS : Multiset.card S = ∑ b ∈ range p, Multiset.card (f b) := by
    rw [hSf, Multiset.card_sum]
    simp
  have hslot : ∀ b ∈ range p, Multiset.card (f b) ≤ 12 - (p - 1) := by
    intro b hb
    have h1 : p - 1 ≤ ∑ b' ∈ (range p).erase b, Multiset.card (f b') := by
      calc p - 1 = ∑ b' ∈ (range p).erase b, 1 := by simp [card_erase_of_mem hb]
        _ ≤ _ := sum_le_sum (fun b' hb' => hcard1 b' (mem_of_mem_erase hb'))
    have h2 := add_sum_erase (range p) (fun b => Multiset.card (f b)) hb
    omega
  -- each class is one of the parts in `derived`
  have hpart : ∀ b ∈ range p, ∃ d ∈ derived M N p (12 - (p - 1)) L, f b = toC v ω d := by
    intro b hb
    rcases hf b hb with h | ⟨T, hT, hvT, h⟩
    · exact ⟨[0], mem_dedupL List.mem_cons_self, by simp [h, toC]⟩
    · have hTc : Multiset.card T = Multiset.card (f b) + 1 := by
        rw [h, Multiset.card_map, Multiset.card_erase_of_mem hvT]
        have := Multiset.card_pos_iff_exists_mem.mpr ⟨_, hvT⟩
        rw [Nat.pred_eq_sub_one]
        omega
      have hsl := hslot b hb
      obtain ⟨R, hR, u, rfl⟩ := hC T hT (by omega)
      obtain ⟨e0, he0, rfl⟩ := Multiset.mem_map.mp hvT
      have he0' : e0 ∈ R := Multiset.mem_coe.mp he0
      refine ⟨dpart M N p R e0, mem_dedupL (List.mem_cons_of_mem _ (List.mem_flatMap.mpr
        ⟨R, List.mem_filter.mpr ⟨hR, ?_⟩, List.mem_map.mpr ⟨e0, he0', rfl⟩⟩)), ?_⟩
      · simp only [card_toC] at hTc
        simp only [decide_eq_true_eq]
        omega
      · rw [h]
        exact dpart_spec hM hω1 hneg (hL R hR).2 he0'
  choose! d hdD hfd using hpart
  set ds := (List.range p).map d with hds
  have hlen : ds.length = p := by simp [ds]
  have hget : ∀ b ∈ range p, ds.getD b [] = d b := by
    intro b hb
    have hb' := mem_range.mp hb
    simp [ds, List.getD_eq_getElem?_getD, hb']
  have hSc : S = toC v ω (combine M N ds) := by
    unfold combine
    rw [toC_flatMap_range hω1, hlen, hSf]
    refine sum_congr rfl (fun b hb => ?_)
    rw [hget b hb, ← hfd b hb, ← pow_mul]
  refine ⟨isort (combine M N ds), List.mem_map.mpr ⟨ds, ?_, rfl⟩, v, by rw [toC_isort, hSc]⟩
  have hmem := mem_choices (derived M N p (12 - (p - 1)) L) ds 12 (by
      intro x hx
      obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hx
      have hb' := mem_range.mpr (List.mem_range.mp hb)
      refine ⟨hdD b hb', ?_⟩
      have := hcard1 b hb'
      rwa [hfd b hb', card_toC] at this) (by
      rw [hds, List.map_map]
      have : ((List.range p).map (List.length ∘ d)).sum = ∑ b ∈ range p, Multiset.card (f b) := by
        rw [Finset.sum, Finset.range_val, Multiset.range, Multiset.map_coe, Multiset.sum_coe]
        congr 1
        exact List.map_congr_left (fun b hb => by
          simp [hfd b (mem_range.mpr (List.mem_range.mp hb))])
      omega)
  rwa [hlen] at hmem

end PolygonLines
