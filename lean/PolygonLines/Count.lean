import PolygonLines.Through

/-!
# Counting the sets of lines through an exterior point by nested lists

`b n j` is the number of sets of `j` lines of the arrangement (chords `x < y < n`) that pass through a
common point outside the circle. `L n j` is the number of nested lists of `j` chords read from the
vertex `0` (`Nested`) whose lines have a common point. For `j ≥ 2`,

  `2 b n j = n L n j`  (`two_mul_b`),

because a nested list read from any vertex `a` gives such a set of lines, and every such set arises
from exactly two readings: from the first near end or from the first far end (Lemma 5.1 of Paper I,
`Oriented.exists_nested` and `Nested.unique`).
-/

namespace PolygonLines

open Complex ComplexConjugate Finset

lemma vertex_add_mod {n : ℕ} (hn : 0 < n) (a m : ℕ) :
    vertex n ((a + m) % n) = vertex n a * vertex n m := by
  rw [vertex_eq_pow, vertex_eq_pow, vertex_eq_pow, ← pow_add]
  have h := (Complex.isPrimitiveRoot_exp n hn.ne').pow_eq_one
  conv_rhs => rw [← Nat.mod_add_div (a + m) n, pow_add, pow_mul, h, one_pow, mul_one]

lemma mem_lineThrough_mul {c p q z : ℂ} (hc : ‖c‖ = 1) :
    z ∈ lineThrough (c * p) (c * q) ↔ z * conj c ∈ lineThrough p q := by
  have hcc : c * conj c = 1 := mul_conj_eq_one hc
  constructor
  · rintro ⟨t, rfl⟩
    exact ⟨t, by linear_combination (p + t * (q - p)) * hcc⟩
  · rintro ⟨t, ht⟩
    refine ⟨t, ?_⟩
    have : z = c * (z * conj c) := by linear_combination -z * hcc
    rw [this, ht]
    ring

/-- Reading from the vertex `a` rotates the lines by `v_a`. -/
lemma mem_L_rot {n : ℕ} (hn : 0 < n) (a m m' : ℕ) (z : ℂ) :
    z ∈ L n ((a + m) % n) ((a + m') % n) ↔ z * conj (vertex n a) ∈ L n m m' := by
  rw [L, L, vertex_add_mod hn, vertex_add_mod hn]
  exact mem_lineThrough_mul (norm_vertex a)

lemma mem_L_comm {n x y : ℕ} {z : ℂ} : z ∈ L n x y ↔ z ∈ L n y x := by
  unfold L lineThrough
  constructor <;> rintro ⟨t, ht⟩ <;> exact ⟨1 - t, by rw [ht]; push_cast; ring⟩

/-- The lines of the nested list `u, v` read from `a` have a common point. -/
def Conc (n a j : ℕ) (u v : Fin j → ℕ) : Prop :=
  ∃ z, ∀ t, z ∈ L n ((a + u t) % n) ((a + v t) % n)

/-- The lines of the nested list `u, v` read from `0` have a common point. -/
def ConcL (n j : ℕ) (u v : Fin j → ℕ) : Prop := ∃ z, ∀ t, z ∈ L n (u t) (v t)

lemma conc_rot {n a j : ℕ} (hn : 0 < n) {u v : Fin j → ℕ} : Conc n a j u v ↔ ConcL n j u v := by
  unfold Conc ConcL
  constructor
  · rintro ⟨z, hz⟩
    exact ⟨z * conj (vertex n a), fun t => (mem_L_rot hn a _ _ z).mp (hz t)⟩
  · rintro ⟨w, hw⟩
    refine ⟨w * vertex n a, fun t => (mem_L_rot hn a _ _ _).mpr ?_⟩
    rw [mul_assoc, mul_conj_eq_one (norm_vertex a), mul_one]
    exact hw t

/-- The common point of the lines of a nested list of at least two chords lies outside the circle. -/
lemma one_lt_norm_of_nested {n j : ℕ} {u v : Fin j → ℕ} (h : Nested n j u v) (hj : 2 ≤ j) {z : ℂ}
    (hz : ∀ t, z ∈ L n (u t) (v t)) : 1 < ‖z‖ := by
  set t0 : Fin j := ⟨0, by omega⟩
  set t1 : Fin j := ⟨1, by omega⟩
  have h01 : t0 < t1 := by simp [t0, t1, Fin.lt_def]
  have a1 := h.mono h01
  have a2 := h.anti h01
  have a3 := h.lt t1 t1
  have a4 := h.ltn t0
  have hu0 := h.zero t0 rfl
  have hpar : vertex n (u t0) * vertex n (v t0) ≠ vertex n (u t1) * vertex n (v t1) := by
    have := (exists_mem_inter_iff (norm_vertex (n := n) (u t0)) (norm_vertex (v t0))
      (norm_vertex (u t1)) (norm_vertex (v t1)) (vertex_injective (by omega) a4 (by omega))
      (vertex_injective (by omega) (by omega) (by omega))
      (fun hh => absurd hh.1 (vertex_injective (by omega) (by omega) (by omega)))
      (fun hh => absurd hh.1 (vertex_injective (by omega) (by omega) (by omega)))).mp
      ⟨z, hz t0, hz t1⟩
    exact this
  rw [one_lt_norm_iff (by omega) a4 (by omega) (by omega) (by omega) (by omega) hpar (hz t0) (hz t1)]
  have b1 : ((u t0 : ℕ) : ℝ) < u t1 := by exact_mod_cast a1
  have b2 : ((v t1 : ℕ) : ℝ) < v t0 := by exact_mod_cast a2
  have b3 : ((u t1 : ℕ) : ℝ) < v t1 := by exact_mod_cast a3
  have : 0 < ((u t1 : ℝ) - u t0) * ((v t1 : ℝ) - u t0) * ((v t0 : ℝ) - u t1) * ((v t0 : ℝ) - v t1) :=
    by apply mul_pos (mul_pos (mul_pos _ _) _) _ <;> linarith
  nlinarith

/-- The pairs `x < y < n`: the chords of the regular `n`-gon. -/
def pairs (n : ℕ) : Finset (ℕ × ℕ) := ((range n) ×ˢ (range n)).filter (fun p => p.1 < p.2)

/-- The sets of `j` chords whose lines pass through a common point outside the circle. -/
noncomputable def bset (n j : ℕ) : Finset (Finset (ℕ × ℕ)) := by
  classical
  exact ((pairs n).powersetCard j).filter (fun T => ∃ z, 1 < ‖z‖ ∧ ∀ p ∈ T, z ∈ L n p.1 p.2)

/-- The unordered pair, as `(min, max)`. -/
def unor (p : ℕ × ℕ) : ℕ × ℕ := (min p.1 p.2, max p.1 p.2)

lemma unor_eq_unor {p q : ℕ × ℕ} (h : unor p = unor q) : p = q ∨ p = (q.2, q.1) := by
  obtain ⟨p1, p2⟩ := p
  obtain ⟨q1, q2⟩ := q
  simp only [unor, Prod.mk.injEq] at h ⊢
  omega

/-- Nested lists read from `0` whose lines have a common point. -/
noncomputable def Lset (n j : ℕ) : Finset ((Fin j → Fin n) × (Fin j → Fin n)) := by
  classical
  exact univ.filter (fun uv => Nested n j (fun t => uv.1 t) (fun t => uv.2 t) ∧
    ConcL n j (fun t => uv.1 t) (fun t => uv.2 t))

/-- The chords of the nested list `x.2` read from `x.1`. -/
def chordsOf (n j : ℕ) (x : ℕ × (Fin j → Fin n) × (Fin j → Fin n)) : Finset (ℕ × ℕ) :=
  (orientedImage n x.1 j (fun t => x.2.1 t) (fun t => x.2.2 t)).image unor

lemma chordsOf_mem_bset {n j : ℕ} (hn : 0 < n) (hj : 2 ≤ j) {x : ℕ × (Fin j → Fin n) × (Fin j → Fin n)}
    (hx : x ∈ (range n) ×ˢ Lset n j) : chordsOf n j x ∈ bset n j := by
  classical
  obtain ⟨a, u, v⟩ := x
  simp only [mem_product, mem_range, Lset, mem_filter, mem_univ, true_and] at hx
  obtain ⟨ha, hN, w, hw⟩ := hx
  have hUn : ∀ t, (u t : ℕ) < n := fun t => (u t).2
  have hVn : ∀ t, (v t : ℕ) < n := fun t => (v t).2
  have key : ∀ t, rot n a ((a + (u t : ℕ)) % n) = (u t : ℕ) ∧ rot n a ((a + (v t : ℕ)) % n) = (v t : ℕ) :=
    fun t => ⟨rot_add ha (hUn t), rot_add ha (hVn t)⟩
  have hne : ∀ t, (a + (u t : ℕ)) % n ≠ (a + (v t : ℕ)) % n := fun t h => by
    have := congrArg (rot n a) h
    rw [(key t).1, (key t).2] at this
    exact absurd this (hN.lt t t).ne
  unfold bset chordsOf
  rw [mem_filter, mem_powersetCard]
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · intro p hp
    simp only [orientedImage, mem_image, mem_univ, true_and] at hp
    obtain ⟨q, ⟨t, rfl⟩, rfl⟩ := hp
    simp only [pairs, mem_filter, mem_product, mem_range, unor]
    have h1 := Nat.mod_lt (a + (u t : ℕ)) hn
    have h2 := Nat.mod_lt (a + (v t : ℕ)) hn
    have : (a + (u t : ℕ)) % n ≠ (a + (v t : ℕ)) % n := hne t
    refine ⟨⟨?_, ?_⟩, ?_⟩ <;> omega
  · rw [orientedImage, image_image, card_image_of_injective, card_univ, Fintype.card_fin]
    intro s t hst
    simp only [Function.comp_apply] at hst
    rcases unor_eq_unor hst with h | h
    · have := congrArg (fun p => rot n a p.1) h
      simp only [(key s).1, (key t).1] at this
      exact hN.mono.injective this
    · have := congrArg (fun p => rot n a p.1) h
      simp only [(key s).1, (key t).2] at this
      exact absurd this (hN.lt s t).ne
  · refine ⟨w * vertex n a, ?_, ?_⟩
    · rw [norm_mul, norm_vertex, mul_one]
      exact one_lt_norm_of_nested hN hj hw
    · intro p hp
      simp only [orientedImage, mem_image, mem_univ, true_and] at hp
      obtain ⟨q, ⟨t, rfl⟩, rfl⟩ := hp
      have hz : w * vertex n a ∈ L n ((a + (u t : ℕ)) % n) ((a + (v t : ℕ)) % n) := by
        rw [mem_L_rot hn, mul_assoc, mul_conj_eq_one (norm_vertex a), mul_one]
        exact hw t
      simp only [unor]
      rcases le_total ((a + (u t : ℕ)) % n) ((a + (v t : ℕ)) % n) with h | h
      · rw [min_eq_left h, max_eq_right h]; exact hz
      · rw [min_eq_right h, max_eq_left h]; exact mem_L_comm.mp hz

/-- The chord `p` oriented so that `τ > 0` at its first end. -/
noncomputable def orientBy (τ : ℕ → ℝ) (p : ℕ × ℕ) : ℕ × ℕ := if 0 < τ p.1 then p else (p.2, p.1)

lemma orientBy_pos {τ : ℕ → ℝ} {p : ℕ × ℕ} (h : τ p.1 * τ p.2 < 0) :
    0 < τ (orientBy τ p).1 ∧ τ (orientBy τ p).2 < 0 := by
  unfold orientBy
  split_ifs with h1
  · exact ⟨h1, by nlinarith⟩
  · push Not at h1
    have : τ p.1 ≠ 0 := fun h0 => by rw [h0] at h; simp at h
    have h1' : τ p.1 < 0 := lt_of_le_of_ne h1 this
    exact ⟨by nlinarith, h1'⟩

lemma unor_orientBy {τ : ℕ → ℝ} {p : ℕ × ℕ} (hp : p.1 < p.2) : unor (orientBy τ p) = p := by
  unfold orientBy unor
  split_ifs <;> obtain ⟨p1, p2⟩ := p <;> simp only [Prod.mk.injEq] at * <;> omega

lemma orientBy_unor {τ : ℕ → ℝ} {q : ℕ × ℕ} (h1 : 0 < τ q.1) (h2 : τ q.2 < 0) :
    orientBy τ (unor q) = q := by
  obtain ⟨x, y⟩ := q
  simp only at h1 h2
  have hxy : x ≠ y := fun h => by subst h; linarith
  unfold orientBy unor
  rcases Nat.lt_or_gt_of_ne hxy with h | h
  · simp [min_eq_left h.le, max_eq_right h.le, h1]
  · have : ¬(0 < τ y) := by linarith
    simp [min_eq_right h.le, max_eq_left h.le, this]

lemma NoAlt.neg {n : ℕ} {σ : ℕ → ℝ} (h : NoAlt n σ) : NoAlt n (fun x => -σ x) := by
  intro p q r s h1 h2 h3 h4 hA
  apply h p q r s h1 h2 h3 h4
  rcases hA with ⟨a, b, c, d⟩ | ⟨a, b, c, d⟩
  · exact Or.inr ⟨by linarith, by linarith, by linarith, by linarith⟩
  · exact Or.inl ⟨by linarith, by linarith, by linarith, by linarith⟩

/-- The chords of `T`, all through the exterior point `P`, oriented by `τ = ± σ_P`, satisfy
`Oriented`. -/
lemma oriented_of_through {n : ℕ} {T : Finset (ℕ × ℕ)} (hT : T ⊆ pairs n) {P : ℂ}
    (hP : 1 < ‖P‖) (hPT : ∀ p ∈ T, P ∈ L n p.1 p.2) {τ : ℕ → ℝ}
    (hτ : ∀ p ∈ T, τ p.1 * τ p.2 < 0) (hna : NoAlt n τ) :
    Oriented n τ (T.image (orientBy τ)) := by
  have hpair : ∀ p ∈ T, p.1 < n ∧ p.2 < n ∧ p.1 < p.2 := fun p hp => by
    have := hT hp
    simp only [pairs, mem_filter, mem_product, mem_range] at this
    exact ⟨this.1.1, this.1.2, this.2⟩
  have hthrough : ∀ p ∈ T, P ∈ L n (orientBy τ p).1 (orientBy τ p).2 := fun p hp => by
    unfold orientBy
    split_ifs
    · exact hPT p hp
    · exact mem_L_comm.mp (hPT p hp)
  have hbd : ∀ p ∈ T, (orientBy τ p).1 < n ∧ (orientBy τ p).2 < n := fun p hp => by
    unfold orientBy; split_ifs <;> simp [hpair p hp]
  have hne : ∀ p ∈ T, (orientBy τ p).1 ≠ (orientBy τ p).2 := fun p hp => by
    have := hpair p hp
    unfold orientBy; split_ifs <;> omega
  have hsign : ∀ p ∈ T, 0 < τ (orientBy τ p).1 ∧ τ (orientBy τ p).2 < 0 :=
    fun p hp => orientBy_pos (hτ p hp)
  have hunor : ∀ p ∈ T, unor (orientBy τ p) = p := fun p hp => unor_orientBy (hpair p hp).2.2
  -- two chords through `P` with a common end are equal
  have inj1 : ∀ p ∈ T, ∀ q ∈ T, (orientBy τ p).1 = (orientBy τ q).1 → p = q := by
    intro p hp q hq h
    have hp' := hthrough p hp
    have hq' := hthrough q hq
    rw [h] at hp'
    have := eq_of_through_common (hbd q hq).1 (hbd p hp).2 (hbd q hq).2
      (h ▸ hne p hp) (hne q hq) hP hp' hq'
    rw [← hunor p hp, ← hunor q hq, show orientBy τ p = orientBy τ q from Prod.ext h this]
  have inj2 : ∀ p ∈ T, ∀ q ∈ T, (orientBy τ p).2 = (orientBy τ q).2 → p = q := by
    intro p hp q hq h
    have hp' := mem_L_comm.mp (hthrough p hp)
    have hq' := mem_L_comm.mp (hthrough q hq)
    rw [h] at hp'
    have := eq_of_through_common (hbd q hq).2 (hbd p hp).1 (hbd q hq).1
      (fun e => hne p hp (h ▸ e.symm)) (fun e => hne q hq e.symm) hP hp' hq'
    rw [← hunor p hp, ← hunor q hq, show orientBy τ p = orientBy τ q from Prod.ext this h]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, hna⟩
  · simp only [forall_mem_image]; exact fun p hp => (hbd p hp).1
  · simp only [forall_mem_image]; exact fun p hp => (hbd p hp).2
  · simp only [forall_mem_image]; exact fun p hp => (hsign p hp).1
  · simp only [forall_mem_image]; exact fun p hp => (hsign p hp).2
  · simp only [forall_mem_image]
    intro p hp q hq h
    rw [inj1 p hp q hq h]
  · simp only [forall_mem_image]
    intro p hp q hq h
    rw [inj2 p hp q hq h]
  · simp only [forall_mem_image]
    intro p hp q hq hpq
    have hpq' : p ≠ q := fun e => hpq (by rw [e])
    apply not_sep_of_through (hbd p hp).1 (hbd p hp).2 (hbd q hq).1 (hbd q hq).2 (hne p hp)
      (hne q hq) hpq ?_ hP (hthrough p hp) (hthrough q hq)
    intro e
    apply hpq'
    rw [← hunor p hp, ← hunor q hq]
    have e' : orientBy τ p = ((orientBy τ q).2, (orientBy τ q).1) := by rw [← e]
    rw [e']
    simp only [unor]
    rw [min_comm, max_comm]

lemma card_orientedImage {n j a : ℕ} (ha : a < n) {u v : Fin j → ℕ} (h : Nested n j u v) :
    (orientedImage n a j u v).card = j := by
  rw [orientedImage, card_image_of_injective, card_univ, Fintype.card_fin]
  intro s t hst
  have := congrArg (fun p => rot n a p.1) hst
  simp only [rot_add ha ((h.lt s s).trans (h.ltn s)), rot_add ha ((h.lt t t).trans (h.ltn t))]
    at this
  exact h.mono.injective this

/-- The readings of a set `T` of chords through an exterior point. -/
noncomputable def readings (n j : ℕ) (T : Finset (ℕ × ℕ)) :
    Finset (ℕ × (Fin j → Fin n) × (Fin j → Fin n)) := by
  classical
  exact ((range n) ×ˢ Lset n j).filter (fun x => chordsOf n j x = T)

lemma mem_readings {n j : ℕ} {T : Finset (ℕ × ℕ)} {x : ℕ × (Fin j → Fin n) × (Fin j → Fin n)} :
    x ∈ readings n j T ↔ x.1 < n ∧ Nested n j (fun t => x.2.1 t) (fun t => x.2.2 t) ∧
      ConcL n j (fun t => x.2.1 t) (fun t => x.2.2 t) ∧ chordsOf n j x = T := by
  classical
  unfold readings Lset
  simp only [mem_filter, mem_product, mem_range, mem_univ, true_and, and_assoc]

/-- A reading of `T`, oriented by `σ_P`, gives either all near ends first or all far ends first. -/
lemma readings_dichotomy {n j : ℕ} {T : Finset (ℕ × ℕ)} (hT : T ⊆ pairs n) {P : ℂ}
    (hP : 1 < ‖P‖) (hPT : ∀ p ∈ T, P ∈ L n p.1 p.2) {x : ℕ × (Fin j → Fin n) × (Fin j → Fin n)}
    (hx : x ∈ readings n j T) :
    orientedImage n x.1 j (fun t => x.2.1 t) (fun t => x.2.2 t) = T.image (orientBy (sigma n P)) ∨
    orientedImage n x.1 j (fun t => x.2.1 t) (fun t => x.2.2 t) =
      T.image (orientBy (fun y => -sigma n P y)) := by
  classical
  obtain ⟨a, u, v⟩ := x
  rw [mem_readings] at hx
  obtain ⟨ha, hN, -, hT'⟩ := hx
  simp only at ha hN hT' ⊢
  set σ := sigma n P with hσ
  set A : Fin j → ℕ := fun t => (a + (u t : ℕ)) % n with hA
  set B : Fin j → ℕ := fun t => (a + (v t : ℕ)) % n with hB
  have hAn : ∀ t, A t < n := fun t => Nat.mod_lt _ (by omega)
  have hBn : ∀ t, B t < n := fun t => Nat.mod_lt _ (by omega)
  have hrA : ∀ t, rot n a (A t) = u t := fun t => rot_add ha (u t).2
  have hrB : ∀ t, rot n a (B t) = v t := fun t => rot_add ha (v t).2
  have hAB : ∀ t, A t ≠ B t := fun t h => by
    have := congrArg (rot n a) h
    rw [hrA, hrB] at this
    exact (hN.lt t t).ne this
  have hmem : ∀ t, unor (A t, B t) ∈ T := fun t => by
    rw [← hT']
    exact mem_image.mpr ⟨(A t, B t), mem_image.mpr ⟨t, mem_univ _, rfl⟩, rfl⟩
  have hthr : ∀ t, P ∈ L n (A t) (B t) := fun t => by
    have := hPT _ (hmem t)
    simp only [unor] at this
    rcases le_total (A t) (B t) with h | h
    · rwa [min_eq_left h, max_eq_right h] at this
    · rw [min_eq_right h, max_eq_left h] at this; exact mem_L_comm.mp this
  have hsg : ∀ t, σ (A t) * σ (B t) < 0 := fun t =>
    sigma_mul_neg (hAn t) (hBn t) (hAB t) hP (hthr t)
  have hna := noAlt_sigma n P
  -- the near ends of all chords have the same sign
  have hsame : (∀ t, 0 < σ (A t)) ∨ (∀ t, σ (A t) < 0) := by
    by_contra hcon
    push Not at hcon
    obtain ⟨⟨s, hs⟩, ⟨t, ht⟩⟩ := hcon
    have hs' : σ (A s) < 0 := lt_of_le_of_ne hs (fun h0 => by have := hsg s; rw [h0] at this; simp at this)
    have ht' : 0 < σ (A t) := lt_of_le_of_ne ht (fun h0 => by
      have := hsg t; rw [← h0] at this; simp at this)
    have hst : s ≠ t := fun e => by subst e; linarith
    have hBs : 0 < σ (B s) := by have := hsg s; nlinarith
    have hBt : σ (B t) < 0 := by have := hsg t; nlinarith
    rcases lt_or_gt_of_ne hst with h | h
    · -- order A s, A t, B t, B s with signs -, +, -, +
      apply hna.cyclic ha (hAn s) (hAn t) (hBn t) (hBn s)
        (by rw [hrA, hrA]; exact hN.mono h) (by rw [hrA, hrB]; exact hN.lt t t)
        (by rw [hrB, hrB]; exact hN.anti h)
      exact Or.inr ⟨hs', ht', hBt, hBs⟩
    · -- order A t, A s, B s, B t with signs +, -, +, -
      apply hna.cyclic ha (hAn t) (hAn s) (hBn s) (hBn t)
        (by rw [hrA, hrA]; exact hN.mono h) (by rw [hrA, hrB]; exact hN.lt s s)
        (by rw [hrB, hrB]; exact hN.anti h)
      exact Or.inl ⟨ht', hs', hBs, hBt⟩
  have hcardO : (orientedImage n a j (fun t => (u t : ℕ)) (fun t => (v t : ℕ))).card = j :=
    card_orientedImage ha ⟨hN.mono, hN.anti, hN.lt, hN.ltn, hN.zero⟩
  have hTcard : T.card = j := by
    rw [← hT', chordsOf, card_image_of_injOn, hcardO]
    intro p hp q hq hpq
    simp only [orientedImage, coe_image, Set.mem_image, coe_univ, Set.mem_univ, true_and] at hp hq
    obtain ⟨s, rfl⟩ := hp
    obtain ⟨t, rfl⟩ := hq
    rcases unor_eq_unor hpq with h | h
    · exact h
    · have := congrArg (fun p => rot n a p.1) h
      simp only at this
      rw [hrA, hrB] at this
      exact absurd this (hN.lt s t).ne
  have hpairT : ∀ p ∈ T, p.1 < p.2 := fun p hp => by
    have := hT hp
    simp only [pairs, mem_filter] at this
    exact this.2
  rcases hsame with hpos | hneg
  · left
    refine (eq_of_subset_of_card_le ?_ ?_)
    · intro q hq
      simp only [orientedImage, mem_image, mem_univ, true_and] at hq
      obtain ⟨t, rfl⟩ := hq
      have hBt : σ (B t) < 0 := by have := hsg t; have := hpos t; nlinarith
      exact mem_image.mpr ⟨_, hmem t, orientBy_unor (hpos t) hBt⟩
    · rw [hcardO, card_image_of_injOn, hTcard]
      intro p hp q hq hpq
      rw [← unor_orientBy (τ := σ) (hpairT p hp), ← unor_orientBy (τ := σ) (hpairT q hq)]
      exact congrArg unor hpq
  · right
    refine (eq_of_subset_of_card_le ?_ ?_)
    · intro q hq
      simp only [orientedImage, mem_image, mem_univ, true_and] at hq
      obtain ⟨t, rfl⟩ := hq
      have hBt : 0 < σ (B t) := by have := hsg t; have := hneg t; nlinarith
      exact mem_image.mpr ⟨_, hmem t, orientBy_unor (τ := fun y => -σ y)
        (by simp only; linarith [hneg t]) (by simp only; linarith)⟩
    · rw [hcardO, card_image_of_injOn, hTcard]
      intro p hp q hq hpq
      rw [← unor_orientBy (τ := fun y => -σ y) (hpairT p hp),
        ← unor_orientBy (τ := fun y => -σ y) (hpairT q hq)]
      exact congrArg unor hpq

lemma exists_reading {n j : ℕ} {τ : ℕ → ℝ} {C T : Finset (ℕ × ℕ)} (hC : Oriented n τ C)
    (hj : C.card = j) (hpos : 0 < j) (hCT : C.image unor = T) {P : ℂ}
    (hPC : ∀ q ∈ C, P ∈ L n q.1 q.2) :
    ∃ x ∈ readings n j T, orientedImage n x.1 j (fun t => x.2.1 t) (fun t => x.2.2 t) = C := by
  obtain ⟨a, ha, U, V, hN, himg⟩ := hC.exists_nested hj hpos
  have hn : 0 < n := by omega
  have hU : ∀ t, U t < n := fun t => (hN.lt t t).trans (hN.ltn t)
  refine ⟨(a, fun t => ⟨U t, hU t⟩, fun t => ⟨V t, hN.ltn t⟩), ?_, himg⟩
  rw [mem_readings]
  refine ⟨ha, hN, ?_, ?_⟩
  · refine ⟨P * conj (vertex n a), fun t => ?_⟩
    have hq : ((a + U t) % n, (a + V t) % n) ∈ C := by
      rw [← himg]; exact mem_image.mpr ⟨t, mem_univ _, rfl⟩
    have h1 : P ∈ L n ((a + U t) % n) ((a + V t) % n) := hPC ((a + U t) % n, (a + V t) % n) hq
    have key := (mem_L_rot hn a (U t) (V t) P).mp h1
    dsimp only
    exact key
  · unfold chordsOf
    simp only
    rw [himg, hCT]

/-- **Exactly two readings.** Each set of `j ≥ 2` chords through a common exterior point is read as
a nested list from exactly two vertices. -/
theorem card_readings {n j : ℕ} (hj : 2 ≤ j) {T : Finset (ℕ × ℕ)} (hT : T ∈ bset n j) :
    (readings n j T).card = 2 := by
  classical
  unfold bset at hT
  rw [mem_filter, mem_powersetCard] at hT
  obtain ⟨⟨hTsub, hTcard⟩, P, hP, hPT⟩ := hT
  have hpair : ∀ p ∈ T, p.1 < n ∧ p.2 < n ∧ p.1 < p.2 := fun p hp => by
    have := hTsub hp
    simp only [pairs, mem_filter, mem_product, mem_range] at this
    exact ⟨this.1.1, this.1.2, this.2⟩
  set σ := sigma n P with hσ
  have hs : ∀ p ∈ T, σ p.1 * σ p.2 < 0 := fun p hp =>
    sigma_mul_neg (hpair p hp).1 (hpair p hp).2.1 (hpair p hp).2.2.ne hP (hPT p hp)
  have hs' : ∀ p ∈ T, (fun y => -σ y) p.1 * (fun y => -σ y) p.2 < 0 := fun p hp => by
    simp only; nlinarith [hs p hp]
  have oP := oriented_of_through hTsub hP hPT hs (noAlt_sigma n P)
  have oM := oriented_of_through hTsub hP hPT hs' (noAlt_sigma n P).neg
  have hinj : ∀ τ : ℕ → ℝ, Set.InjOn (orientBy τ) T := fun τ p hp q hq h => by
    rw [← unor_orientBy (τ := τ) (hpair p hp).2.2, ← unor_orientBy (τ := τ) (hpair q hq).2.2, h]
  have cP : (T.image (orientBy σ)).card = j := by rw [card_image_of_injOn (hinj _), hTcard]
  have cM : (T.image (orientBy fun y => -σ y)).card = j := by
    rw [card_image_of_injOn (hinj _), hTcard]
  have uP : ∀ τ : ℕ → ℝ, (T.image (orientBy τ)).image unor = T := fun τ => by
    rw [image_image]
    conv_rhs => rw [← image_id (s := T)]
    exact image_congr (fun p hp => unor_orientBy (hpair p hp).2.2)
  have thr : ∀ τ : ℕ → ℝ, ∀ q ∈ T.image (orientBy τ), P ∈ L n q.1 q.2 := fun τ q hq => by
    obtain ⟨p, hp, rfl⟩ := mem_image.mp hq
    unfold orientBy
    split_ifs
    · exact hPT p hp
    · exact mem_L_comm.mp (hPT p hp)
  obtain ⟨xP, hxP, eP⟩ := exists_reading oP cP (by omega) (uP _) (thr _)
  obtain ⟨xM, hxM, eM⟩ := exists_reading oM cM (by omega) (uP _) (thr _)
  -- uniqueness of a reading with a given orientation
  have huniq : ∀ x ∈ readings n j T, ∀ y ∈ readings n j T,
      orientedImage n x.1 j (fun t => x.2.1 t) (fun t => x.2.2 t) =
        orientedImage n y.1 j (fun t => y.2.1 t) (fun t => y.2.2 t) → x = y := by
    intro x hx y hy hxy
    rw [mem_readings] at hx hy
    obtain ⟨e1, e2, e3⟩ := Nested.unique hx.2.1 hy.2.1 hx.1 hy.1 (by omega) hxy
    obtain ⟨a, u, v⟩ := x
    obtain ⟨b, u', v'⟩ := y
    simp only at e1 e2 e3
    subst e1
    have hu : u = u' := funext fun t => Fin.ext (congrFun e2 t)
    have hv : v = v' := funext fun t => Fin.ext (congrFun e3 t)
    rw [hu, hv]
  have hne : xP ≠ xM := by
    intro h
    rw [h, eM] at eP
    obtain ⟨p, hp⟩ : T.Nonempty := card_pos.mp (by omega)
    have h1 := (orientBy_pos (τ := σ) (hs p hp)).1
    have hmem : orientBy σ p ∈ T.image (orientBy fun y => -σ y) := eP ▸ mem_image_of_mem _ hp
    obtain ⟨q, hq, hq'⟩ := mem_image.mp hmem
    have h2 := (orientBy_pos (τ := fun y => -σ y) (hs' q hq)).1
    rw [hq'] at h2
    linarith
  have : readings n j T = {xP, xM} := by
    ext x
    simp only [mem_insert, mem_singleton]
    constructor
    · intro hx
      rcases readings_dichotomy hTsub hP hPT hx with h | h
      · exact Or.inl (huniq x hx xP hxP (h.trans eP.symm))
      · exact Or.inr (huniq x hx xM hxM (h.trans eM.symm))
    · rintro (rfl | rfl)
      · exact hxP
      · exact hxM
  rw [this, card_insert_of_notMem (by simpa using hne), card_singleton]

/-- **`b_j = (n/2) L_j`** (Paper I, Section 5): for `j ≥ 2`, the number of sets of `j` lines through a
common point outside the circle, counted twice, is `n` times the number of nested lists read from
`0` whose lines have a common point. -/
theorem two_mul_b {n j : ℕ} (hn : 0 < n) (hj : 2 ≤ j) :
    2 * (bset n j).card = n * (Lset n j).card := by
  classical
  have h1 : ((range n) ×ˢ Lset n j).card = n * (Lset n j).card := by
    rw [card_product, card_range]
  rw [← h1, card_eq_sum_card_fiberwise (f := chordsOf n j) (t := bset n j)
    (fun x hx => chordsOf_mem_bset hn hj hx)]
  rw [mul_comm, ← smul_eq_mul, ← sum_const]
  refine sum_congr rfl (fun T hT => ?_)
  rw [← card_readings hj hT]
  unfold readings
  congr 1

end PolygonLines
