import PolygonLines.Exterior

/-!
# The nested order of the lines through an exterior point

Lemma 5.1 of Paper I: the lines of the arrangement through a point `P` outside the circle meet the
circle in the nested order `a_1, a_2, …, a_k, b_k, …, b_1`. We prove it from two facts of
`Exterior`: each line through `P` has one end on each side of the polar of `P`
(`polar_mul_neg`), and a real affine function cannot alternate in sign along four vertices in
cyclic order (`no_alternation`).

This file first works with an abstract sign function `σ` on the vertex indices `0, …, n - 1` that
does not alternate along four indices (`NoAlt`), and with indices read from a starting vertex `a`:
`rot n a x = (x - a) mod n`.
-/

namespace PolygonLines

/-- The signs `σ p, σ q, σ r, σ s` alternate. -/
def Alt (σ : ℕ → ℝ) (p q r s : ℕ) : Prop :=
  (0 < σ p ∧ σ q < 0 ∧ 0 < σ r ∧ σ s < 0) ∨ (σ p < 0 ∧ 0 < σ q ∧ σ r < 0 ∧ 0 < σ s)

lemma Alt.rotate {σ : ℕ → ℝ} {p q r s : ℕ} (h : Alt σ p q r s) : Alt σ q r s p := by
  rcases h with ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩
  · exact Or.inr ⟨h2, h3, h4, h1⟩
  · exact Or.inl ⟨h2, h3, h4, h1⟩

/-- `σ` does not alternate along four indices below `n` in increasing order. -/
def NoAlt (n : ℕ) (σ : ℕ → ℝ) : Prop :=
  ∀ p q r s, p < q → q < r → r < s → s < n → ¬Alt σ p q r s

/-- The index `x` read from the starting vertex `a`. -/
def rot (n a x : ℕ) : ℕ := (x + n - a) % n

lemma rot_eq {n a x : ℕ} (ha : a < n) (hx : x < n) :
    rot n a x = if a ≤ x then x - a else x + n - a := by
  unfold rot
  split_ifs with h
  · rw [show x + n - a = (x - a) + n by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
  · exact Nat.mod_eq_of_lt (by omega)

lemma rot_lt {n a x : ℕ} (ha : a < n) : rot n a x < n := Nat.mod_lt _ (by omega)

/-- No alternation along four indices in cyclic order, read from any starting vertex. -/
lemma NoAlt.cyclic {n : ℕ} {σ : ℕ → ℝ} (h : NoAlt n σ) {a p q r s : ℕ} (ha : a < n)
    (hp : p < n) (hq : q < n) (hr : r < n) (hs : s < n)
    (h1 : rot n a p < rot n a q) (h2 : rot n a q < rot n a r) (h3 : rot n a r < rot n a s) :
    ¬Alt σ p q r s := by
  intro hA
  simp only [rot_eq ha hp, rot_eq ha hq, rot_eq ha hr, rot_eq ha hs] at h1 h2 h3
  have A1 := hA.rotate
  have A2 := A1.rotate
  have A3 := A2.rotate
  by_cases cp : a ≤ p <;> by_cases cq : a ≤ q <;> by_cases cr : a ≤ r <;> by_cases cs : a ≤ s <;>
    simp only [cp, cq, cr, cs, ↓reduceIte] at h1 h2 h3 <;>
    first
    | omega
    | exact h p q r s (by omega) (by omega) (by omega) hs hA
    | exact h q r s p (by omega) (by omega) (by omega) hp A1
    | exact h r s p q (by omega) (by omega) (by omega) hq A2
    | exact h s p q r (by omega) (by omega) (by omega) hr A3

/-- `r` lies strictly between `p` and `q`. -/
def Btw (p q r : ℕ) : Prop := (p < r ∧ r < q) ∨ (q < r ∧ r < p)

/-- The chords `p q` and `r s` separate each other (cross). -/
def Sep (p q r s : ℕ) : Prop := ¬(Btw p q r ↔ Btw p q s)

/-- Reading from another starting vertex does not change which chords cross. -/
lemma sep_rot_iff {n a p q r s : ℕ} (ha : a < n) (hp : p < n) (hq : q < n) (hr : r < n)
    (hs : s < n) (hpr : p ≠ r) (hps : p ≠ s) (hqr : q ≠ r) (hqs : q ≠ s) : Sep (rot n a p) (rot n a q) (rot n a r) (rot n a s) ↔ Sep p q r s := by
  unfold Sep Btw
  rw [rot_eq ha hp, rot_eq ha hq, rot_eq ha hr, rot_eq ha hs]
  by_cases cp : a ≤ p <;> by_cases cq : a ≤ q <;> by_cases cr : a ≤ r <;> by_cases cs : a ≤ s <;>
    simp only [cp, cq, cr, cs, ↓reduceIte] <;> omega

lemma rot_self {n a : ℕ} (ha : a < n) : rot n a a = 0 := by
  rw [rot_eq ha ha]; simp

lemma rot_injective {n a x y : ℕ} (ha : a < n) (hx : x < n) (hy : y < n)
    (h : rot n a x = rot n a y) : x = y := by
  rw [rot_eq ha hx, rot_eq ha hy] at h
  by_cases c1 : a ≤ x <;> by_cases c2 : a ≤ y <;> simp only [c1, c2, ↓reduceIte] at h <;> omega

/-- The chords through an exterior point, each oriented from its end with `σ > 0` (near the
point) to its end with `σ < 0`. -/
structure Oriented (n : ℕ) (σ : ℕ → ℝ) (C : Finset (ℕ × ℕ)) : Prop where
  lt1 : ∀ p ∈ C, p.1 < n
  lt2 : ∀ p ∈ C, p.2 < n
  pos : ∀ p ∈ C, 0 < σ p.1
  neg : ∀ p ∈ C, σ p.2 < 0
  inj1 : ∀ p ∈ C, ∀ q ∈ C, p.1 = q.1 → p = q
  inj2 : ∀ p ∈ C, ∀ q ∈ C, p.2 = q.2 → p = q
  noSep : ∀ p ∈ C, ∀ q ∈ C, p ≠ q → ¬Sep p.1 p.2 q.1 q.2
  noAlt : NoAlt n σ

/-- Some near end comes first: read from it, all near ends precede all far ends. -/
lemma Oriented.exists_start {n : ℕ} {σ : ℕ → ℝ} {C : Finset (ℕ × ℕ)} (hC : Oriented n σ C)
    (hne : C.Nonempty) :
    ∃ p₀ ∈ C, ∀ p ∈ C, ∀ q ∈ C, rot n p₀.1 p.1 < rot n p₀.1 q.2 := by
  obtain ⟨q₀, hq₀⟩ := hne
  set f₀ := q₀.2 with hf₀
  have hf₀n : f₀ < n := hC.lt2 q₀ hq₀
  obtain ⟨p₀, hp₀, hmin⟩ := C.exists_min_image (fun p => rot n f₀ p.1) ⟨q₀, hq₀⟩
  refine ⟨p₀, hp₀, fun p hp q hq => ?_⟩
  set a := p₀.1 with hadef
  have han : a < n := hC.lt1 p₀ hp₀
  have hpn : p.1 < n := hC.lt1 p hp
  have hqn : q.2 < n := hC.lt2 q hq
  by_contra hcon
  push Not at hcon
  have hne1 : q.2 ≠ p.1 := fun h => by
    have := hC.pos p hp; have := hC.neg q hq; rw [h] at *; linarith
  have hne2 : q.2 ≠ a := fun h => by
    have := hC.pos p₀ hp₀; have := hC.neg q hq; rw [h] at *; linarith
  have hne3 : p.1 ≠ f₀ := fun h => by
    have := hC.pos p hp; have := hC.neg q₀ hq₀; rw [← hf₀, ← h] at *; linarith
  have hne4 : a ≠ f₀ := fun h => by
    have := hC.pos p₀ hp₀; have := hC.neg q₀ hq₀; rw [← hf₀, ← hadef, h] at *; linarith
  have hlt : rot n a q.2 < rot n a p.1 := by
    rcases hcon.lt_or_eq with h | h
    · exact h
    · exact absurd (rot_injective han hqn hpn h) hne1
  have h0 : rot n a a < rot n a q.2 := by
    rw [rot_self han]
    rcases Nat.eq_zero_or_pos (rot n a q.2) with h | h
    · exact absurd (rot_injective han hqn han (h.trans (rot_self han).symm)) hne2
    · exact h
  have hm := hmin p hp
  have h3 : rot n a p.1 < rot n a f₀ := by
    have e1 := rot_eq han hpn
    have e2 := rot_eq han hf₀n
    have e3 := rot_eq hf₀n han
    have e4 := rot_eq hf₀n hpn
    rw [e3, e4] at hm
    rw [e1, e2]
    by_cases c1 : a ≤ p.1 <;> by_cases c2 : a ≤ f₀ <;> by_cases c3 : f₀ ≤ a <;>
      by_cases c4 : f₀ ≤ p.1 <;> simp only [c1, c2, c3, c4, ↓reduceIte] at hm ⊢ <;> omega
  exact hC.noAlt.cyclic han han hqn hpn hf₀n h0 hlt h3
    (Or.inl ⟨hC.pos p₀ hp₀, hC.neg q hq, hC.pos p hp, hC.neg q₀ hq₀⟩)

lemma Oriented.ne12 {n : ℕ} {σ : ℕ → ℝ} {C : Finset (ℕ × ℕ)} (hC : Oriented n σ C) {p q : ℕ × ℕ}
    (hp : p ∈ C) (hq : q ∈ C) : p.1 ≠ q.2 := fun h => by
  have := hC.pos p hp; have := hC.neg q hq; rw [h] at *; linarith

/-- Read from a start with all near ends first, the far ends come in the reverse order. -/
lemma Oriented.anti {n : ℕ} {σ : ℕ → ℝ} {C : Finset (ℕ × ℕ)} (hC : Oriented n σ C) {a : ℕ}
    (ha : a < n) (hblock : ∀ p ∈ C, ∀ q ∈ C, rot n a p.1 < rot n a q.2) {p q : ℕ × ℕ}
    (hp : p ∈ C) (hq : q ∈ C) (hlt : rot n a p.1 < rot n a q.1) :
    rot n a q.2 < rot n a p.2 := by
  have hpq : p ≠ q := fun h => by rw [h] at hlt; exact lt_irrefl _ hlt
  have h11 : p.1 ≠ q.1 := fun h => hpq (hC.inj1 p hp q hq h)
  have h22 : p.2 ≠ q.2 := fun h => hpq (hC.inj2 p hp q hq h)
  by_contra hcon
  push Not at hcon
  have hlt2 : rot n a p.2 < rot n a q.2 := by
    rcases hcon.lt_or_eq with h | h
    · exact h
    · exact absurd (rot_injective ha (hC.lt2 p hp) (hC.lt2 q hq) h) h22
  apply hC.noSep p hp q hq hpq
  rw [← sep_rot_iff ha (hC.lt1 p hp) (hC.lt2 p hp) (hC.lt1 q hq) (hC.lt2 q hq) h11
    (hC.ne12 hp hq) (hC.ne12 hq hp).symm h22]
  have := hblock q hq p hp
  unfold Sep Btw
  omega

lemma rot_add {n a m : ℕ} (ha : a < n) (hm : m < n) : rot n a ((a + m) % n) = m := by
  have hx : (a + m) % n < n := Nat.mod_lt _ (by omega)
  rw [rot_eq ha hx]
  rcases Nat.lt_or_ge (a + m) n with h | h
  · rw [Nat.mod_eq_of_lt h]
    split_ifs <;> omega
  · have e : (a + m) % n = a + m - n := by
      rw [Nat.mod_eq_sub_mod h, Nat.mod_eq_of_lt (by omega)]
    rw [e]
    split_ifs <;> omega

lemma add_rot {n a x : ℕ} (ha : a < n) (hx : x < n) : (a + rot n a x) % n = x := by
  rw [rot_eq ha hx]
  split_ifs with h
  · rw [show a + (x - a) = x by omega, Nat.mod_eq_of_lt hx]
  · rw [show a + (x + n - a) = x + n by omega, Nat.add_mod_right, Nat.mod_eq_of_lt hx]

/-- A *nested list* of `j` chords read from `0`: `u` increasing, `v` decreasing, all `u` before all
`v`, and `u 0 = 0`. Chord `t` joins `u t` and `v t`. -/
structure Nested (n j : ℕ) (u v : Fin j → ℕ) : Prop where
  mono : StrictMono u
  anti : StrictAnti v
  lt : ∀ s t, u s < v t
  ltn : ∀ t, v t < n
  zero : ∀ t : Fin j, t.val = 0 → u t = 0

/-- The chords of a nested list, read from the vertex `a`, oriented from `u` to `v`. -/
def orientedImage (n a j : ℕ) (u v : Fin j → ℕ) : Finset (ℕ × ℕ) :=
  Finset.univ.image (fun t => ((a + u t) % n, (a + v t) % n))

/-- **The chords through an exterior point are nested** (abstract form): read from a suitable near
end, they form a nested list. -/
theorem Oriented.exists_nested {n j : ℕ} {σ : ℕ → ℝ} {C : Finset (ℕ × ℕ)} (hC : Oriented n σ C)
    (hj : C.card = j) (hpos : 0 < j) :
    ∃ a < n, ∃ u v : Fin j → ℕ, Nested n j u v ∧ orientedImage n a j u v = C := by
  classical
  obtain ⟨p₀, hp₀, hblock⟩ := hC.exists_start (Finset.card_pos.mp (hj ▸ hpos))
  set a := p₀.1 with hadef
  have ha : a < n := hC.lt1 p₀ hp₀
  set A := C.image (fun p => rot n a p.1) with hAdef
  have hA : A.card = j := by
    rw [hAdef, Finset.card_image_of_injOn, hj]
    intro p hp q hq h
    exact hC.inj1 p hp q hq (rot_injective ha (hC.lt1 p hp) (hC.lt1 q hq) h)
  set u : Fin j → ℕ := ⇑(A.orderEmbOfFin hA) with hudef
  have hmem : ∀ t, ∃ p ∈ C, rot n a p.1 = u t := fun t =>
    Finset.mem_image.mp (A.orderEmbOfFin_mem hA t)
  choose P hPC hPu using hmem
  refine ⟨a, ha, u, fun t => rot n a (P t).2, ⟨(A.orderEmbOfFin hA).strictMono, ?_, ?_, ?_, ?_⟩, ?_⟩
  · intro s t hst
    have h1 : u s < u t := (A.orderEmbOfFin hA).strictMono hst
    rw [← hPu s, ← hPu t] at h1
    exact hC.anti ha hblock (hPC s) (hPC t) h1
  · intro s t
    rw [← hPu s]
    exact hblock _ (hPC s) _ (hPC t)
  · intro t
    exact rot_lt ha
  · intro t ht
    have h0 : 0 ∈ A := Finset.mem_image.mpr ⟨p₀, hp₀, by rw [← hadef]; exact rot_self ha⟩
    have : t = ⟨0, hpos⟩ := Fin.ext ht
    rw [this, hudef, Finset.orderEmbOfFin_zero hA hpos]
    exact Nat.le_zero.mp (Finset.min'_le A 0 h0)
  · ext ⟨x, y⟩
    simp only [orientedImage, Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨t, ht⟩
      rw [← hPu t, add_rot ha (hC.lt1 _ (hPC t)), add_rot ha (hC.lt2 _ (hPC t))] at ht
      rw [← ht]
      exact hPC t
    · intro hxy
      have hr : rot n a x ∈ Set.range u := by
        rw [hudef, Finset.range_orderEmbOfFin]
        exact Finset.mem_image.mpr ⟨(x, y), hxy, rfl⟩
      obtain ⟨t, ht⟩ := hr
      refine ⟨t, ?_⟩
      have heq : P t = (x, y) := hC.inj1 _ (hPC t) _ hxy
        (rot_injective ha (hC.lt1 _ (hPC t)) (hC.lt1 _ hxy) ((hPu t).trans ht))
      rw [← hPu t, add_rot ha (hC.lt1 _ (hPC t)), add_rot ha (hC.lt2 _ (hPC t)), heq]

/-- The near ends of a nested list read from `a`, and the block property. -/
lemma Nested.block {n j a : ℕ} {u v : Fin j → ℕ} (h : Nested n j u v) (ha : a < n)
    {p q : ℕ × ℕ} (hp : p ∈ orientedImage n a j u v) (hq : q ∈ orientedImage n a j u v) :
    rot n a p.1 < rot n a q.2 := by
  simp only [orientedImage, Finset.mem_image, Finset.mem_univ, true_and] at hp hq
  obtain ⟨s, rfl⟩ := hp
  obtain ⟨t, rfl⟩ := hq
  have hu : u s < n := (h.lt s t).trans (h.ltn t)
  rw [rot_add ha hu, rot_add ha (h.ltn t)]
  exact h.lt s t

/-- **Uniqueness of the reading.** A set of oriented chords is the image of at most one nested list
read from at most one vertex. -/
theorem Nested.unique {n j a a' : ℕ} {u v u' v' : Fin j → ℕ} (h : Nested n j u v)
    (h' : Nested n j u' v') (ha : a < n) (ha' : a' < n) (hpos : 0 < j)
    (himg : orientedImage n a j u v = orientedImage n a' j u' v') :
    a = a' ∧ u = u' ∧ v = v' := by
  classical
  set C := orientedImage n a j u v with hCdef
  have mem : ∀ t, ((a + u t) % n, (a + v t) % n) ∈ C := fun t =>
    Finset.mem_image.mpr ⟨t, Finset.mem_univ _, rfl⟩
  have mem' : ∀ t, ((a' + u' t) % n, (a' + v' t) % n) ∈ C := fun t => by
    rw [himg]; exact Finset.mem_image.mpr ⟨t, Finset.mem_univ _, rfl⟩
  have hun : ∀ t, u t < n := fun t => (h.lt t t).trans (h.ltn t)
  have hun' : ∀ t, u' t < n := fun t => (h'.lt t t).trans (h'.ltn t)
  set t0 : Fin j := ⟨0, hpos⟩
  -- `a` and `a'` are near ends
  have hA : (a, (a + v t0) % n) ∈ C := by
    have := mem t0
    rwa [h.zero t0 rfl, add_zero, Nat.mod_eq_of_lt ha] at this
  have hA' : (a', (a' + v' t0) % n) ∈ C := by
    have := mem' t0
    rwa [h'.zero t0 rfl, add_zero, Nat.mod_eq_of_lt ha'] at this
  have haa : a = a' := by
    by_contra hne
    -- a far end `y`
    set y := (a + v t0) % n with hy
    have hyn : y < n := Nat.mod_lt _ (by omega)
    have b1 := h.block ha hA' hA
    have b2 := h'.block ha' (himg ▸ hA) (himg ▸ hA)
    simp only at b1 b2
    rw [rot_eq ha ha', rot_eq ha hyn] at b1
    rw [rot_eq ha' ha, rot_eq ha' hyn] at b2
    by_cases c1 : a ≤ a' <;> by_cases c2 : a ≤ y <;> by_cases c3 : a' ≤ y <;>
      by_cases c4 : a' ≤ a <;> simp only [c1, c2, c3, c4, ↓reduceIte] at b1 b2 <;> omega
  subst haa
  -- the near ends read from `a` are the values of `u` and of `u'`
  have hrange : ∀ t, u t ∈ (C.image (fun p => rot n a p.1)) := fun t =>
    Finset.mem_image.mpr ⟨_, mem t, rot_add ha (hun t)⟩
  have hrange' : ∀ t, u' t ∈ (C.image (fun p => rot n a p.1)) := fun t =>
    Finset.mem_image.mpr ⟨_, mem' t, rot_add ha (hun' t)⟩
  have hcard : (C.image (fun p => rot n a p.1)).card = j := by
    have hinj : Function.Injective (fun t => ((a + u t) % n, (a + v t) % n)) := by
      intro s t hst
      have := congrArg (fun p => rot n a p.1) hst
      simp only [rot_add ha (hun s), rot_add ha (hun t)] at this
      exact h.mono.injective this
    have hC : C.card = j := by
      rw [hCdef, orientedImage, Finset.card_image_of_injective _ hinj, Finset.card_univ,
        Fintype.card_fin]
    rw [Finset.card_image_of_injOn, hC]
    intro p hp q hq hpq
    simp only [hCdef, orientedImage, Finset.coe_image, Set.mem_image, Finset.coe_univ,
      Set.mem_univ, true_and] at hp hq
    obtain ⟨s, rfl⟩ := hp
    obtain ⟨t, rfl⟩ := hq
    simp only [rot_add ha (hun s), rot_add ha (hun t)] at hpq
    rw [h.mono.injective hpq]
  have huu : u = u' := by
    rw [Finset.orderEmbOfFin_unique hcard hrange h.mono,
      Finset.orderEmbOfFin_unique hcard hrange' h'.mono]
  subst huu
  refine ⟨rfl, rfl, funext fun t => ?_⟩
  -- the chord with near end `u t` is unique
  have := mem' t
  simp only [hCdef, orientedImage, Finset.mem_image, Finset.mem_univ, true_and] at this
  obtain ⟨s, hs⟩ := this
  have h1 := congrArg (fun p => rot n a p.1) hs
  simp only [rot_add ha (hun s), rot_add ha (hun t)] at h1
  have hst := h.mono.injective h1
  subst hst
  have h2 := congrArg (fun p => rot n a p.2) hs
  simp only [rot_add ha (h.ltn s), rot_add ha (h'.ltn s)] at h2
  exact h2

end PolygonLines
