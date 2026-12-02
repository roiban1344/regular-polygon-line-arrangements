import PolygonLines.Table107
import PolygonLines.ConjData

/-!
# Relations stable under complex conjugation

The twelve roots of unity `e ^ (± i π α_r)` of a solution of `∑ cos (π α_r) = 0` form a relation
stable under complex conjugation. This file decomposes such relations.

* `conj_decomp` (Lemma 4 of Poonen and Rubinstein): a relation of weight at most `12` stable under
  conjugation is a sum of minimal relations, each of which is stable under conjugation or comes
  with its conjugate.
* `selfconj_enum`: the minimal relations of weight at most `12` stable under conjugation are the
  62 relations of `SC62`, with exponents with respect to a primitive 4620th root of unity `η`.

Both rest on one observation. If a rotation `u T₀` (`‖u‖ = 1`, `T₀ ∈ L107` with exponents with
respect to `ω = η ^ 2`) contains an element `u ω ^ a` and its conjugate `u ω ^ b`, then
`u ^ 2 = ω ^ (-a-b)`, so `u = ± η ^ (-a-b)` (`exists_candK`): there are finitely many such rotations,
and the kernel checks them (`ConjData`). Poonen and Rubinstein check the last case of Lemma 4 (two
relations of type `(R_5 : R_3)`) with Mathematica; here it is `overlap6_ok`.
-/

namespace PolygonLines

open Finset

local notation "cj" => starRingEnd ℂ

variable {η : ℂ}

lemma conj_eq_inv_of_norm {z : ℂ} (h : ‖z‖ = 1) : cj z = z⁻¹ := by
  rw [Complex.inv_def, Complex.normSq_eq_norm_sq, h]
  simp

lemma norm_of_root {z : ℂ} (h : ∃ n, 0 < n ∧ z ^ n = 1) : ‖z‖ = 1 := by
  obtain ⟨n, hn, h⟩ := h
  exact Complex.norm_eq_one_of_pow_eq_one h hn.ne'

lemma conj_eta_pow (hη : IsPrimitiveRoot η 4620) {e : ℕ} (he : e ≤ 4620) :
    cj (η ^ e) = η ^ ((4620 - e) % 4620) := by
  have hn : ‖η‖ = 1 := hη.norm'_eq_one (by norm_num)
  rw [map_pow, conj_eq_inv_of_norm hn, pow_mod_of_pow_eq_one hη.pow_eq_one, inv_pow]
  refine (eq_inv_of_mul_eq_one_left ?_).symm
  rw [← pow_add, Nat.sub_add_cancel he, hη.pow_eq_one]

lemma map_conj_toC (hη : IsPrimitiveRoot η 4620) {E : List ℕ} (hE : ∀ e ∈ E, e < 4620) :
    (toC 1 η E).map cj = toC 1 η (negL 4620 E) := by
  unfold toC negL
  rw [Multiset.map_map, ← Multiset.map_coe, Multiset.map_map]
  exact Multiset.map_congr rfl (fun e he => by
    simp [conj_eta_pow hη (hE e (Multiset.mem_coe.mp he)).le])

lemma lt_of_mem_negL {E : List ℕ} {e : ℕ} (he : e ∈ negL 4620 E) : e < 4620 := by
  obtain ⟨x, -, rfl⟩ := List.mem_map.mp he
  exact Nat.mod_lt _ (by norm_num)

lemma lt_of_mem_rotL {k : ℕ} {R : List ℕ} {e : ℕ} (he : e ∈ rotL k R) : e < 4620 := by
  obtain ⟨x, -, rfl⟩ := List.mem_map.mp he
  exact Nat.mod_lt _ (by norm_num)

/-- Distinct exponents below `4620` give distinct roots, so equal multisets have permuted lists. -/
lemma perm_of_toC_eq (hη : IsPrimitiveRoot η 4620) {E₁ E₂ : List ℕ} (h₁ : ∀ e ∈ E₁, e < 4620)
    (h₂ : ∀ e ∈ E₂, e < 4620) (h : toC 1 η E₁ = toC 1 η E₂) : E₁.Perm E₂ := by
  have hinj : Set.InjOn (fun e : ℕ => (1 : ℂ) * η ^ e) {e | e < 4620} :=
    fun i hi j hj hij => hη.pow_inj hi hj (by simpa using hij)
  have key : ∀ E : List ℕ, (∀ e ∈ E, e < 4620) →
      (toC 1 η E).map (Function.invFunOn (fun e : ℕ => (1 : ℂ) * η ^ e) {e | e < 4620}) = E := by
    intro E hE
    unfold toC
    rw [Multiset.map_map]
    conv_rhs => rw [← Multiset.map_id (E : Multiset ℕ)]
    exact Multiset.map_congr rfl (fun e he =>
      hinj.leftInvOn_invFunOn (show e < 4620 from hE e (Multiset.mem_coe.mp he)))
  exact Multiset.coe_eq_coe.mp (by rw [← key E₁ h₁, ← key E₂ h₂, h])

lemma toC_rotL (hη : IsPrimitiveRoot η 4620) (k : ℕ) (R : List ℕ) :
    toC (η ^ k) (η ^ 2) R = toC 1 η (rotL k R) := by
  unfold rotL
  rw [toC_map hη.pow_eq_one]
  unfold toC
  exact Multiset.map_congr rfl (fun e _ => by rw [← pow_mul, ← pow_add, one_mul])

/-- If `u ω ^ b` is the conjugate of `u ω ^ a` (`ω = η ^ 2`), then `u = ± η ^ (-a-b)`. -/
lemma exists_candK (hη : IsPrimitiveRoot η 4620) {u : ℂ} (hu : ‖u‖ = 1) {a b : ℕ} (ha : a < 2310)
    (hb : b < 2310) (h : cj (u * (η ^ 2) ^ a) = u * (η ^ 2) ^ b) :
    ∃ s ∈ [0, 2310], u = η ^ candK a b s := by
  have hn : ‖η‖ = 1 := hη.norm'_eq_one (by norm_num)
  have hη0 : η ≠ 0 := by rintro rfl; simp at hn
  have hu0 : u ≠ 0 := by rintro rfl; simp at hu
  rw [map_mul, map_pow, map_pow, conj_eq_inv_of_norm hu, conj_eq_inv_of_norm hn] at h
  -- `(u η ^ (a + b)) ^ 2 = 1`
  have hsq : (u * η ^ (a + b)) ^ 2 = 1 := by
    have : u * (η ^ 2) ^ b * (u * η ^ (2 * a)) = 1 := by
      rw [← h, pow_mul, inv_pow, inv_pow]
      field_simp
    calc (u * η ^ (a + b)) ^ 2 = u * (η ^ 2) ^ b * (u * η ^ (2 * a)) := by ring
      _ = 1 := this
  have hcand : ∀ s, η ^ candK a b s * η ^ (a + b) = η ^ s := by
    intro s
    unfold candK
    rw [pow_mod_of_pow_eq_one hη.pow_eq_one, ← pow_add,
      show 4620 + s - a - b + (a + b) = 4620 + s by omega, pow_add, hη.pow_eq_one, one_mul]
  have hfac : (u * η ^ (a + b) - 1) * (u * η ^ (a + b) + 1) = 0 := by
    linear_combination hsq
  have hηab : η ^ (a + b) ≠ 0 := pow_ne_zero _ hη0
  rcases mul_eq_zero.mp hfac with h1 | h1
  · refine ⟨0, by simp, mul_right_cancel₀ hηab ?_⟩
    rw [hcand, pow_zero]
    linear_combination h1
  · refine ⟨2310, by simp, mul_right_cancel₀ hηab ?_⟩
    rw [hcand, (hη.pow (by norm_num) (show 4620 = 2310 * 2 by norm_num)).eq_neg_one_of_two_right]
    linear_combination h1

/-- If `u ω ^ d = η ^ c`, then `u = η ^ (c - 2d)`. -/
lemma eq_of_mul_pow (hη : IsPrimitiveRoot η 4620) {u : ℂ} {c d : ℕ} (hd : d < 2310)
    (h : η ^ c = u * (η ^ 2) ^ d) : u = η ^ ((c + 4620 - 2 * d) % 4620) := by
  have hη0 : η ≠ 0 := by
    rintro rfl
    have := hη.pow_eq_one
    simp at this
  refine mul_right_cancel₀ (pow_ne_zero (2 * d) hη0) ?_
  rw [pow_mod_of_pow_eq_one hη.pow_eq_one, ← pow_add, show c + 4620 - 2 * d + 2 * d = c + 4620 by
    omega, pow_add, hη.pow_eq_one, mul_one, h, pow_mul]

/-- A decomposition of `S` into minimal relations, each stable under conjugation (`A`) or paired with
its conjugate (`P`). -/
def ConjDecomp (S : Multiset ℂ) (A P : List (Multiset ℂ)) : Prop :=
  S = A.sum + (P.map (fun T => T + T.map cj)).sum ∧
    (∀ B ∈ A, IsMinimal B ∧ B.map cj = B) ∧ ∀ T ∈ P, IsMinimal T

lemma map_conj_conj (T : Multiset ℂ) : (T.map cj).map cj = T := by
  rw [Multiset.map_map]
  conv_rhs => rw [← Multiset.map_id T]
  exact Multiset.map_congr rfl (fun z _ => by simp)

lemma conj_sub {S T : Multiset ℂ} (hTS : T ≤ S) (hc : S.map cj = S) (hT : T.map cj = T) :
    (S - T).map cj = S - T := by
  have h2 := add_tsub_cancel_of_le hTS
  have h := congrArg (Multiset.map cj) h2
  rw [Multiset.map_add, hT, hc] at h
  exact add_left_cancel (h.trans h2.symm)

/-- The relations of `L107` of weight at most 6 are those of `PB4`. -/
lemma mem_PB4 {R : List ℕ} (hR : R ∈ L107) (hl : R.length ≤ 6) : R ∈ PB4 := by
  have := List.all_eq_true.mp PB4_ok R hR
  simp only [Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, not_le] at this
  rcases this with h | h
  · omega
  · exact List.contains_iff_mem.mp h

/-- The minimal relations of weight at most `6` are rotations of `R_2`, `R_3`, `R_5`,
`(R_5 : R_3)`. -/
lemma small_relation (hη : IsPrimitiveRoot η 4620) {T : Multiset ℂ} (hT : IsMinimal T)
    (hr : ∀ z ∈ T, ∃ n, 0 < n ∧ z ^ n = 1) (hw : Multiset.card T ≤ 6) :
    ∃ R ∈ PB4, ∃ u, ‖u‖ = 1 ∧ T = toC u (η ^ 2) R := by
  have hω : IsPrimitiveRoot (η ^ 2) 2310 := hη.pow (by norm_num) (by norm_num)
  obtain ⟨R, hR, u, rfl⟩ := table107 hω hT hr (by omega)
  refine ⟨R, mem_PB4 hR (by simpa using hw), u, ?_, rfl⟩
  obtain ⟨x, hx⟩ := Multiset.exists_mem_of_ne_zero hT.1
  have hxn := norm_of_root (hr x hx)
  obtain ⟨a, -, rfl⟩ := Multiset.mem_map.mp hx
  simpa only [norm_mul, norm_pow, hη.norm'_eq_one (by norm_num), one_pow, mul_one] using hxn

/-- **Lemma 4 of Poonen and Rubinstein.** -/
theorem conj_decomp (hη : IsPrimitiveRoot η 4620) : ∀ (n : ℕ) (S : Multiset ℂ),
    Multiset.card S = n → n ≤ 12 → S.sum = 0 → S.map cj = S →
    (∀ z ∈ S, ∃ m, 0 < m ∧ z ^ m = 1) → ∃ A P, ConjDecomp S A P := by
  classical
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro S hn hw hS hc hr
  by_cases h0 : S = 0
  · exact ⟨[], [], by simp [h0], by simp, by simp⟩
  -- a nonzero sub-multiset with sum zero of least weight
  have hex : ∃ k, ∃ T ≤ S, T ≠ 0 ∧ T.sum = 0 ∧ Multiset.card T = k := ⟨_, S, le_rfl, h0, hS, rfl⟩
  obtain ⟨T, hTS, hT0, hTs, hTk⟩ := Nat.find_spec hex
  have hTmin_card : ∀ T' ≤ S, T' ≠ 0 → T'.sum = 0 → Multiset.card T ≤ Multiset.card T' :=
    fun T' h1 h2 h3 => hTk ▸ Nat.find_min' hex ⟨T', h1, h2, h3, rfl⟩
  have hTmin : IsMinimal T := ⟨hT0, hTs, fun T' hT' hs => by
    by_cases h : T' = 0
    · exact Or.inl h
    · exact Or.inr (Multiset.eq_of_le_of_card_le hT' (hTmin_card T' (hT'.trans hTS) h hs))⟩
  have hTr : ∀ z ∈ T, ∃ m, 0 < m ∧ z ^ m = 1 := fun z hz => hr z (Multiset.mem_of_le hTS hz)
  have hSsplit := add_tsub_cancel_of_le hTS
  by_cases hTS' : T = S
  · subst hTS'
    exact ⟨[T], [], by simp, by simpa using ⟨hTmin, hc⟩, by simp⟩
  have hST : S - T ≠ 0 := by
    intro h
    exact hTS' (le_antisymm hTS (tsub_eq_zero_iff_le.mp h))
  have hsum' : (S - T).sum = 0 := by
    have := congrArg Multiset.sum hSsplit
    rw [Multiset.sum_add, hTs, zero_add] at this
    rw [this, hS]
  have hcard' := hTmin_card _ (Multiset.sub_le_self _ _) hST hsum'
  have hcardS : Multiset.card S = Multiset.card T + Multiset.card (S - T) := by
    conv_lhs => rw [← hSsplit]
    rw [Multiset.card_add]
  have hT6 : Multiset.card T ≤ 6 := by omega
  have hTbS : T.map cj ≤ S := hc ▸ Multiset.map_le_map hTS
  by_cases ha : T.map cj = T
  · -- `T` is stable: remove it
    obtain ⟨A, P, hd, hA, hP⟩ := ih (Multiset.card (S - T))
      (by have := Multiset.card_pos.mpr hT0; omega) (S - T) rfl (by omega) hsum'
      (conj_sub hTS hc ha) (fun z hz => hr z (Multiset.mem_of_le (Multiset.sub_le_self _ _) hz))
    refine ⟨T :: A, P, ?_, ?_, hP⟩
    · rw [List.sum_cons, add_assoc, ← hd, hSsplit]
    · intro B hB
      rcases List.mem_cons.mp hB with rfl | hB
      · exact ⟨hTmin, ha⟩
      · exact hA B hB
  by_cases hb : T + T.map cj ≤ S
  · -- `T` and its conjugate are disjoint: remove both
    have hTT : (T + T.map cj).map cj = T + T.map cj := by
      rw [Multiset.map_add, map_conj_conj, add_comm]
    have hsplit2 := add_tsub_cancel_of_le hb
    have hsum2 : (S - (T + T.map cj)).sum = 0 := by
      have := congrArg Multiset.sum hsplit2
      have hTb : (T.map cj).sum = 0 := by
        rw [← map_multiset_sum, hTs, map_zero]
      rw [Multiset.sum_add, Multiset.sum_add, hTs, hTb, zero_add, zero_add] at this
      rw [this, hS]
    have hcard2 : Multiset.card (S - (T + T.map cj)) < n := by
      have := congrArg Multiset.card hsplit2
      rw [Multiset.card_add, Multiset.card_add] at this
      have := Multiset.card_pos.mpr hT0
      omega
    obtain ⟨A, P, hd, hA, hP⟩ := ih _ hcard2 (S - (T + T.map cj)) rfl (by omega) hsum2
      (conj_sub hb hc hTT)
      (fun z hz => hr z (Multiset.mem_of_le (Multiset.sub_le_self _ _) hz))
    refine ⟨A, T :: P, ?_, hA, ?_⟩
    · rw [List.map_cons, List.sum_cons, ← hsplit2, hd]
      abel
    · intro T' hT'
      rcases List.mem_cons.mp hT' with rfl | hT'
      · exact hTmin
      · exact hP T' hT'
  -- otherwise `T` contains some `x` and its conjugate
  exfalso
  obtain ⟨x, hxT, hxT'⟩ : ∃ x ∈ T, cj x ∈ T := by
    rw [Multiset.le_iff_count] at hb
    push Not at hb
    obtain ⟨x, hx⟩ := hb
    rw [Multiset.count_add] at hx
    have h1 := Multiset.le_iff_count.mp hTS x
    have h2 := Multiset.le_iff_count.mp hTbS x
    have hx1 : x ∈ T := Multiset.count_pos.mp (by omega)
    have hx2 : x ∈ T.map cj := Multiset.count_pos.mp (by omega)
    obtain ⟨y, hy, rfl⟩ := Multiset.mem_map.mp hx2
    exact ⟨cj y, hx1, by simpa using hy⟩
  obtain ⟨R, hR, u, hu, hTu⟩ := small_relation hη hTmin hTr hT6
  have hRb : ∀ e ∈ R, e < 2310 := (bounds_of_boundsOK L107_ok R (by
    simp only [PB4, List.mem_cons, List.not_mem_nil, or_false] at hR
    rcases hR with rfl | rfl | rfl | rfl <;> decide)).2
  rw [hTu] at hxT hxT'
  obtain ⟨a, haR, rfl⟩ := Multiset.mem_map.mp hxT
  obtain ⟨b, hbR, hb'⟩ := Multiset.mem_map.mp hxT'
  obtain ⟨s, hs, rfl⟩ := exists_candK hη hu (hRb a haR) (hRb b hbR) hb'.symm
  set E := rotL (candK a b s) R with hE
  have hTE : T = toC 1 η E := by rw [hTu, toC_rotL hη]
  have hTbar : T.map cj = toC 1 η (negL 4620 E) := by
    rw [hTE, map_conj_toC hη (fun e he => lt_of_mem_rotL he)]
  have hR4 : R ∈ PB4.take 3 ∨ R = [0, 77, 539, 1001, 1463, 1540] := by
    simp only [PB4, List.mem_cons, List.not_mem_nil, or_false] at hR
    simp only [PB4, List.take, List.mem_cons, List.not_mem_nil, or_false]
    tauto
  rcases hR4 with hR3 | rfl
  · -- weight at most 5: `T` is stable
    have hchk := overlap_ok
    simp only [overlapCheck, List.all_eq_true] at hchk
    have := hchk R hR3 a (Multiset.mem_coe.mp haR) b (Multiset.mem_coe.mp hbR) s hs
    exact ha (by rw [hTbar, hTE]; exact toC_perm (List.isPerm_iff.mp this))
  · -- weight 6: the rest `T'` is also of type `(R_5 : R_3)`
    have hcT : Multiset.card T = 6 := by rw [hTE]; simp [E, rotL]
    have hcT' : Multiset.card (S - T) = 6 := by omega
    have hT'min : IsMinimal (S - T) := ⟨hST, hsum', fun T'' hT'' hs'' => by
      by_cases h : T'' = 0
      · exact Or.inl h
      · right
        refine Multiset.eq_of_le_of_card_le hT'' ?_
        have := hTmin_card T'' (hT''.trans (Multiset.sub_le_self _ _)) h hs''
        omega⟩
    obtain ⟨R', hR', u', -, hT'u⟩ := small_relation hη hT'min
      (fun z hz => hr z (Multiset.mem_of_le (Multiset.sub_le_self _ _) hz)) (by omega)
    have hR'6 : R' = [0, 77, 539, 1001, 1463, 1540] := by
      have hl : R'.length = 6 := by rw [← hcT', hT'u, card_toC]
      simp only [PB4, List.mem_cons, List.not_mem_nil, or_false] at hR'
      rcases hR' with rfl | rfl | rfl | rfl <;> simp at hl ⊢
    subst hR'6
    -- an element `y` of the conjugate of `T` lies in `S - T`
    obtain ⟨y, hyT, hyT'⟩ : ∃ y ∈ T.map cj, y ∈ S - T := by
      have hnle : ¬ T.map cj ≤ T := fun hle => ha (Multiset.eq_of_le_of_card_le hle (by simp))
      rw [Multiset.le_iff_count] at hnle
      push Not at hnle
      obtain ⟨y, hy⟩ := hnle
      have h1 := Multiset.le_iff_count.mp hTbS y
      have h2 : Multiset.count y S = Multiset.count y T + Multiset.count y (S - T) := by
        conv_lhs => rw [← hSsplit]
        rw [Multiset.count_add]
      exact ⟨y, Multiset.count_pos.mp (by omega), Multiset.count_pos.mp (by omega)⟩
    rw [hTbar] at hyT
    obtain ⟨c, hcE, rfl⟩ := Multiset.mem_map.mp hyT
    rw [hT'u] at hyT'
    obtain ⟨d, hdR, hd⟩ := Multiset.mem_map.mp hyT'
    have hd' : d < 2310 := by
      have := Multiset.mem_coe.mp hdR
      simp only [List.mem_cons, List.not_mem_nil, or_false] at this
      omega
    rw [one_mul] at hd
    have hu' := eq_of_mul_pow hη hd' hd.symm
    set E' := rotL ((c + 4620 - 2 * d) % 4620) [0, 77, 539, 1001, 1463, 1540] with hE'
    have hT'E : S - T = toC 1 η E' := by rw [hT'u, hu', toC_rotL hη]
    -- `S = T + T'` is stable under conjugation
    have hSE : S = toC 1 η (E ++ E') := by rw [toC_append, ← hTE, ← hT'E, hSsplit]
    have hbd : ∀ e ∈ E ++ E', e < 4620 := by
      intro e he
      rcases List.mem_append.mp he with he | he <;> exact lt_of_mem_rotL he
    have hperm : (negL 4620 (E ++ E')).isPerm (E ++ E') = true := by
      refine List.isPerm_iff.mpr (perm_of_toC_eq hη (fun e he => lt_of_mem_negL he) hbd ?_)
      rw [← map_conj_toC hη hbd, ← hSE, hc]
    have hchk := overlap6_ok
    simp only [overlap6Check, List.all_eq_true] at hchk
    have := hchk a (Multiset.mem_coe.mp haR) b (Multiset.mem_coe.mp hbR) s hs c
      (Multiset.mem_coe.mp hcE) d (Multiset.mem_coe.mp hdR)
    rw [← hE, ← hE', hperm] at this
    simp only [Bool.not_true, Bool.false_or, Bool.or_eq_true] at this
    rcases this with h | h
    · exact ha (by rw [hTbar, hTE]; exact toC_perm (List.isPerm_iff.mp h))
    · exact hb (by rw [hTbar, toC_perm (List.isPerm_iff.mp h), ← hT'E, hSsplit])

/-- The minimal relations of weight at most `12` stable under conjugation are the 62 relations of
`SC62`. -/
theorem selfconj_enum (hη : IsPrimitiveRoot η 4620) {B : Multiset ℂ} (hB : IsMinimal B)
    (hr : ∀ z ∈ B, ∃ n, 0 < n ∧ z ^ n = 1) (hw : Multiset.card B ≤ 12) (hc : B.map cj = B) :
    ∃ E ∈ SC62, B = toC 1 η E := by
  have hω : IsPrimitiveRoot (η ^ 2) 2310 := hη.pow (by norm_num) (by norm_num)
  obtain ⟨R, hR, u, rfl⟩ := table107 hω hB hr hw
  have hRb := bounds_of_boundsOK L107_ok R hR
  obtain ⟨a, R₀, rfl⟩ : ∃ a R₀, R = a :: R₀ := by
    cases R with
    | nil => simp at hRb
    | cons a R₀ => exact ⟨a, R₀, rfl⟩
  have hx : u * (η ^ 2) ^ a ∈ toC u (η ^ 2) (a :: R₀) :=
    Multiset.mem_map.mpr ⟨a, by simp, rfl⟩
  have hu : ‖u‖ = 1 := by
    have := norm_of_root (hr _ hx)
    simpa only [norm_mul, norm_pow, hη.norm'_eq_one (by norm_num), one_pow, mul_one] using this
  have hx' : cj (u * (η ^ 2) ^ a) ∈ toC u (η ^ 2) (a :: R₀) := by
    rw [← hc]
    exact Multiset.mem_map_of_mem _ hx
  obtain ⟨b, hbR, hb⟩ := Multiset.mem_map.mp hx'
  obtain ⟨s, hs, rfl⟩ := exists_candK hη hu (hRb.2 a (by simp)) (hRb.2 b (Multiset.mem_coe.mp hbR))
    hb.symm
  set E := rotL (candK a b s) (a :: R₀) with hE
  have hBE : toC (η ^ candK a b s) (η ^ 2) (a :: R₀) = toC 1 η E := toC_rotL hη _ _
  have hperm : (negL 4620 E).isPerm E = true := by
    refine List.isPerm_iff.mpr (perm_of_toC_eq hη (fun e he => lt_of_mem_negL he)
      (fun e he => lt_of_mem_rotL he) ?_)
    rw [← map_conj_toC hη (fun e he => lt_of_mem_rotL he), ← hBE, hc]
  have hchk := sc_ok
  simp only [scCheck, List.all_eq_true] at hchk
  have := hchk (a :: R₀) hR
  simp only [List.all_eq_true] at this
  have := this b (Multiset.mem_coe.mp hbR) s hs
  rw [← hE, hperm] at this
  simp only [Bool.not_true, Bool.false_or] at this
  exact ⟨isort E, List.contains_iff_mem.mp this, by rw [hBE, toC_isort]⟩

end PolygonLines
