import PolygonLines.Exterior24

/-!
# The main statement from the interior formula

The intersection points split into those inside the circle, the `n` vertices, and those outside
(`card_intersectionPoints`). With the interior count of Poonen and Rubinstein as a hypothesis
(`IPR`), the exterior formula (`card_extPoints_formula`) gives `MainStatement` (`mainStatement_of_PR`).
-/

namespace PolygonLines

open Complex FL

/-- The intersection points strictly inside the circle (the center included). -/
def interiorPoints (n : ℕ) : Set ℂ := {z | z ∈ intersectionPoints n ∧ ‖z‖ < 1}

/-- The intersection points on the circle. -/
def circlePoints (n : ℕ) : Set ℂ := {z | z ∈ intersectionPoints n ∧ ‖z‖ = 1}

/-- The interior count of Poonen and Rubinstein for even `n` (the center included). -/
def IPR (n : ℕ) : ℚ :=
  (n.choose 4 : ℚ) + (-5 * n ^ 3 + 45 * n ^ 2 - 70 * n + 24) / 24 - 3 * n / 2 * δ 4 n +
    (-45 * n ^ 2 + 262 * n) / 6 * δ 6 n + 42 * n * δ 12 n + 60 * n * δ 18 n + 35 * n * δ 24 n -
    38 * n * δ 30 n - 82 * n * δ 42 n - 330 * n * δ 60 n - 144 * n * δ 84 n - 96 * n * δ 90 n -
    144 * n * δ 120 n - 96 * n * δ 210 n

/-- A line through two points of the circle meets the circle only there. -/
lemma eq_of_mem_line_norm {a b z : ℂ} (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (hab : a ≠ b) (hz : z ∈ lineThrough a b)
    (hz1 : ‖z‖ = 1) : z = a ∨ z = b := by
  obtain ⟨t, rfl⟩ := hz
  have h := normSq_sub_one ha hb t
  have h1 : normSq (a + t * (b - a)) = 1 := by rw [normSq_eq_norm_sq, hz1, one_pow]
  rw [h1, sub_self] at h
  have h2 : normSq (b - a) ≠ 0 := by rw [normSq_eq_zero.ne]; exact sub_ne_zero.mpr (Ne.symm hab)
  have : t * (t - 1) = 0 := by
    have := h.symm
    rcases mul_eq_zero.mp this with h3 | h3
    · exact h3
    · exact absurd h3 h2
  rcases mul_eq_zero.mp this with h3 | h3
  · left; rw [h3]; simp
  · right; rw [show t = 1 by linarith]; simp

lemma vertex_mem_line (n i j : ℕ) : vertex n i ∈ lineThrough (vertex n i) (vertex n j) ∧
    vertex n j ∈ lineThrough (vertex n i) (vertex n j) :=
  ⟨⟨0, by simp⟩, ⟨1, by simp⟩⟩

/-- The chord through two different vertices. -/
def chordOf {n : ℕ} (i j : Fin n) (h : i ≠ j) : Chord n :=
  if hij : i < j then ⟨(i, j), hij⟩ else ⟨(j, i), lt_of_le_of_ne (not_lt.mp hij) (Ne.symm h)⟩

lemma chordOf_lt {n : ℕ} {i j : Fin n} (h : i ≠ j) (hij : i < j) : chordOf i j h = ⟨(i, j), hij⟩ := by
  unfold chordOf; exact dif_pos hij

lemma chordOf_gt {n : ℕ} {i j : Fin n} (h : i ≠ j) (hij : ¬ i < j) :
    chordOf i j h = ⟨(j, i), lt_of_le_of_ne (not_lt.mp hij) (Ne.symm h)⟩ := by
  unfold chordOf; exact dif_neg hij

lemma mem_chordOf {n : ℕ} (i j : Fin n) (h : i ≠ j) : vertex n i ∈ (chordOf i j h).line ∧ vertex n j ∈ (chordOf i j h).line := by
  by_cases hij : i < j
  · rw [chordOf_lt h hij]; exact vertex_mem_line n i j
  · rw [chordOf_gt h hij]; exact ⟨(vertex_mem_line n j i).2, (vertex_mem_line n j i).1⟩

instance (n : ℕ) : Fintype (Chord n) := by unfold Chord; infer_instance

/-- **The intersection points on the circle are the vertices** (`n ≥ 3`). -/
theorem circlePoints_eq {n : ℕ} (hn : 3 ≤ n) : circlePoints n = Set.range (fun k : Fin n => vertex n k) := by
  ext z
  constructor
  · rintro ⟨⟨c, d, -, hc, -⟩, hz⟩
    have hne := vertex_injective c.1.1.2 c.1.2.2 (Fin.val_ne_of_ne (ne_of_lt c.2))
    rcases eq_of_mem_line_norm (norm_vertex _) (norm_vertex _) hne hc hz with h | h
    · exact ⟨c.1.1, h.symm⟩
    · exact ⟨c.1.2, h.symm⟩
  · rintro ⟨k, rfl⟩
    refine ⟨?_, norm_vertex _⟩
    have hn0 : 0 < n := by omega
    set m1 : Fin n := ⟨((k : ℕ) + 1) % n, Nat.mod_lt _ hn0⟩
    set m2 : Fin n := ⟨((k : ℕ) + 2) % n, Nat.mod_lt _ hn0⟩
    have h1 : k ≠ m1 := by
      intro h; have := congrArg Fin.val h; simp only [m1] at this
      have hk := k.isLt
      rcases Nat.lt_or_ge ((k : ℕ) + 1) n with h' | h'
      · rw [Nat.mod_eq_of_lt h'] at this; omega
      · rw [Nat.mod_eq_sub_mod h', Nat.mod_eq_of_lt (by omega)] at this; omega
    have h2 : k ≠ m2 := by
      intro h; have := congrArg Fin.val h; simp only [m2] at this
      have hk := k.isLt
      rcases Nat.lt_or_ge ((k : ℕ) + 2) n with h' | h'
      · rw [Nat.mod_eq_of_lt h'] at this; omega
      · rw [Nat.mod_eq_sub_mod h', Nat.mod_eq_of_lt (by omega)] at this; omega
    have h12 : m1 ≠ m2 := by
      intro h; have := congrArg Fin.val h; simp only [m1, m2] at this
      have hk := k.isLt
      rcases Nat.lt_or_ge ((k : ℕ) + 1) n with h' | h'
      · rcases Nat.lt_or_ge ((k : ℕ) + 2) n with h'' | h''
        · rw [Nat.mod_eq_of_lt h', Nat.mod_eq_of_lt h''] at this; omega
        · rw [Nat.mod_eq_of_lt h', Nat.mod_eq_sub_mod h'', Nat.mod_eq_of_lt (by omega)] at this; omega
      · rw [Nat.mod_eq_sub_mod h', Nat.mod_eq_of_lt (by omega)] at this
        rw [Nat.mod_eq_sub_mod (by omega : n ≤ (k : ℕ) + 2), Nat.mod_eq_of_lt (by omega)] at this; omega
    refine ⟨chordOf k m1 h1, chordOf k m2 h2, ?_, (mem_chordOf k m1 h1).1, (mem_chordOf k m2 h2).1⟩
    intro h
    have e : ∀ (a b : Fin n) (hab : a ≠ b), ({(chordOf a b hab).1.1, (chordOf a b hab).1.2} : Finset (Fin n)) = {a, b} := by
      intro a b hab
      by_cases hab' : a < b
      · rw [chordOf_lt hab hab']
      · rw [chordOf_gt hab hab']; exact Finset.pair_comm _ _
    have := e k m1 h1
    rw [h, e k m2 h2] at this
    have hm : m1 ∈ ({k, m2} : Finset (Fin n)) := by rw [this]; simp
    simp at hm
    rcases hm with hm | hm
    · exact h1 hm.symm
    · exact h12 hm

lemma vertex_inj_fin {n : ℕ} {a b : Fin n} (h : vertex n a = vertex n b) : a = b :=
  Fin.ext (by_contra fun hne => vertex_injective a.2 b.2 hne h)

/-- Two different chords meet in at most one point. -/
lemma inter_subsingleton {n : ℕ} {c d : Chord n} (h : c ≠ d) : (c.line ∩ d.line).Subsingleton := by
  intro z hz z' hz'
  have hab := vertex_injective c.1.1.2 c.1.2.2 (Fin.val_ne_of_ne (ne_of_lt c.2))
  have hcd := vertex_injective d.1.1.2 d.1.2.2 (Fin.val_ne_of_ne (ne_of_lt d.2))
  have hne : ¬(vertex n c.1.1 = vertex n d.1.1 ∧ vertex n c.1.2 = vertex n d.1.2) := by
    rintro ⟨h1, h2⟩
    have e1 := vertex_inj_fin h1
    have e2 := vertex_inj_fin h2
    exact h (Subtype.ext (Prod.ext e1 e2))
  have hne' : ¬(vertex n c.1.1 = vertex n d.1.2 ∧ vertex n c.1.2 = vertex n d.1.1) := by
    rintro ⟨h1, h2⟩
    have e1 := vertex_inj_fin h1
    have e2 := vertex_inj_fin h2
    have hc := c.2
    rw [e1, e2] at hc
    exact absurd d.2 (not_lt.mpr (le_of_lt hc))
  have hp := (exists_mem_inter_iff (norm_vertex _) (norm_vertex _) (norm_vertex _) (norm_vertex _) hab hcd
    hne hne').mp ⟨z, hz.1, hz.2⟩
  exact eq_of_mem_inter (norm_vertex _) (norm_vertex _) (norm_vertex _) (norm_vertex _) hab hcd hp
    hz.1 hz.2 hz'.1 hz'.2

/-- The intersection points are finite in number. -/
lemma intersectionPoints_finite (n : ℕ) : (intersectionPoints n).Finite := by
  classical
  have : intersectionPoints n ⊆ ⋃ cd : Chord n × Chord n, if cd.1 = cd.2 then ∅ else cd.1.line ∩ cd.2.line := by
    rintro z ⟨c, d, hcd, hc, hd⟩
    simp only [Set.mem_iUnion]
    exact ⟨(c, d), by simp [hcd, hc, hd]⟩
  refine Set.Finite.subset (Set.finite_iUnion (fun cd => ?_)) this
  split_ifs with h
  · exact Set.finite_empty
  · exact (inter_subsingleton h).finite

/-- **The intersection points: inside, on, and outside the circle.** -/
theorem card_intersectionPoints {n : ℕ} (hn : 3 ≤ n) :
    (intersectionPoints n).ncard = (interiorPoints n).ncard + n + (extPoints n).ncard := by
  have hf := intersectionPoints_finite n
  have e : intersectionPoints n = (interiorPoints n ∪ circlePoints n) ∪ extPoints n := by
    ext z
    simp only [Set.mem_union, interiorPoints, circlePoints, extPoints, Set.mem_setOf_eq]
    constructor
    · intro h
      rcases lt_trichotomy ‖z‖ 1 with h1 | h1 | h1
      · exact Or.inl (Or.inl ⟨h, h1⟩)
      · exact Or.inl (Or.inr ⟨h, h1⟩)
      · exact Or.inr ⟨h, h1⟩
    · rintro ((h | h) | h) <;> exact h.1
  have f1 : (interiorPoints n).Finite := hf.subset (fun z h => h.1)
  have f2 : (circlePoints n).Finite := hf.subset (fun z h => h.1)
  have f3 : (extPoints n).Finite := hf.subset (fun z h => h.1)
  rw [e, Set.ncard_union_eq _ (f1.union f2) f3, Set.ncard_union_eq _ f1 f2]
  · rw [circlePoints_eq hn, Set.ncard_range_of_injective]
    · simp
    · intro a b h
      exact Fin.ext (by_contra fun hne => vertex_injective a.2 b.2 hne h)
  · rw [Set.disjoint_left]; intro z h1 h2; have := h1.2; have := h2.2; linarith
  · rw [Set.disjoint_left]
    rintro z (h1 | h1) h2 <;> have := h1.2 <;> have := h2.2 <;> linarith

lemma cast_choose_four (m : ℕ) : (m.choose 4 : ℚ) = m * (m - 1) * (m - 2) * (m - 3) / 24 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.choose_succ_succ', Nat.cast_add, ih, QP.PolyLe.cast_choose_three]
    push_cast; ring

lemma dZ_eq {m n : ℕ} : (dZ m n : ℚ) = δ m n := by
  unfold dZ δ
  simp only [Nat.dvd_iff_mod_eq_zero]
  split_ifs <;> simp

/-- **The main statement, with the interior formula of Poonen and Rubinstein as a hypothesis.** -/
theorem mainStatement_of_PR (hPR : ∀ n : ℕ, 4 ≤ n → Even n → ((interiorPoints n).ncard : ℚ) = IPR n) :
    MainStatement := by
  intro n hn he
  rw [card_intersectionPoints (by omega)]
  have hX := card_extPoints_formula (by omega) he
  have hX' : ((extPoints n).ncard : ℚ) = (tgt identX.cs n : ℚ) / 24 := by
    rw [← hX]; push_cast; ring
  push_cast
  rw [hPR n hn he, hX']
  simp only [tgt, identX, mList, List.getD_cons_zero, List.getD_cons_succ, List.range_succ, List.range_zero,
    List.map_append, List.map_cons, List.map_nil, List.sum_append, List.sum_cons, List.sum_nil]
  unfold IPR V
  push_cast
  simp only [dZ_eq, cast_choose_four]
  ring

end PolygonLines
