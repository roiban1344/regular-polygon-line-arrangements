import PolygonLines.Basic
import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots
import Mathlib.RingTheory.RootsOfUnity.Complex

/-!
# Galois conjugation preserves the incidences of the arrangement

Lines through two points `a ≠ b` of the unit circle are described by the equation
`z + a b z̄ = a + b`. From it, whether two such lines meet, and whether three of them pass through
one point, are polynomial conditions in `a, b, c, …` with rational coefficients.
When the points are powers of a primitive `n`-th root of unity `ζ`, these conditions are values
of a fixed polynomial at `ζ`, and a polynomial vanishes at `ζ` exactly when the cyclotomic
polynomial `Φₙ` divides it. Hence they hold for `ζ` if and only if they hold for any other
primitive `n`-th root `ξ`, for example `ξ = ζ ^ u` with `u` coprime to `n`.

Geometrically: relabelling the vertices of the regular `n`-gon by `k ↦ u k` (drawing the star
polygon `{n/u}`) maps intersection points to intersection points and keeps the set of lines through
each point. Points may move between the inside and the outside of the circle.
-/

namespace PolygonLines

open Complex Polynomial ComplexConjugate

section UnitCircle

variable {a b c d e f z : ℂ}

lemma mul_conj_eq_one (ha : ‖a‖ = 1) : a * conj a = 1 := by
  have h := RCLike.mul_conj a
  rw [ha] at h
  simpa using h

lemma conj_eq_inv (ha : ‖a‖ = 1) : conj a = a⁻¹ :=
  eq_inv_of_mul_eq_one_right (mul_conj_eq_one ha)

lemma ne_zero_of_norm_eq_one (ha : ‖a‖ = 1) : a ≠ 0 := by
  rintro rfl
  simp at ha

/-- The line through two points `a ≠ b` of the unit circle is `{z | z + a b z̄ = a + b}`. -/
theorem mem_lineThrough_iff (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (hab : a ≠ b) :
    z ∈ lineThrough a b ↔ z + a * b * conj z = a + b := by
  have haa := mul_conj_eq_one ha
  have hbb := mul_conj_eq_one hb
  constructor
  · rintro ⟨t, rfl⟩
    have hc : conj (a + (t : ℂ) * (b - a)) = conj a + t * (conj b - conj a) := by
      simp [map_add, map_mul, map_sub, Complex.conj_ofReal]
    rw [hc]
    linear_combination (b - t * b) * haa + t * a * hbb
  · intro h
    have hba : b - a ≠ 0 := sub_ne_zero.mpr hab.symm
    have hba' : conj b - conj a ≠ 0 := by
      rw [← map_sub]
      exact (_root_.map_ne_zero _).mpr hba
    have key : a * b * ((conj z - conj a) * (b - a) - (z - a) * (conj b - conj a)) = 0 := by
      linear_combination (b - a) * h + (b * (z - a) - b * (b - a)) * haa - a * (z - a) * hbb
    have hX : (conj z - conj a) * (b - a) = (z - a) * (conj b - conj a) :=
      sub_eq_zero.mp ((mul_eq_zero.mp key).resolve_left
        (mul_ne_zero (ne_zero_of_norm_eq_one ha) (ne_zero_of_norm_eq_one hb)))
    have hconj : conj ((z - a) / (b - a)) = (z - a) / (b - a) := by
      rw [map_div₀, map_sub, map_sub, div_eq_div_iff hba' hba]
      exact hX
    obtain ⟨t, ht⟩ := Complex.conj_eq_iff_real.mp hconj
    refine ⟨t, ?_⟩
    rw [← ht, div_mul_cancel₀ _ hba]
    ring

/-- Two lines through points of the unit circle with `a b ≠ c d` meet. -/
theorem exists_mem_inter (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (hc : ‖c‖ = 1) (hd : ‖d‖ = 1)
    (hab : a ≠ b) (hcd : c ≠ d) (h : a * b ≠ c * d) :
    ∃ z, z ∈ lineThrough a b ∧ z ∈ lineThrough c d := by
  have ha0 := ne_zero_of_norm_eq_one ha
  have hb0 := ne_zero_of_norm_eq_one hb
  have hc0 := ne_zero_of_norm_eq_one hc
  have hd0 := ne_zero_of_norm_eq_one hd
  have h' : a * b - c * d ≠ 0 := sub_ne_zero.mpr h
  have h'' : c * d - a * b ≠ 0 := sub_ne_zero.mpr h.symm
  set w := (a + b - c - d) / (a * b - c * d) with hw
  have hden : a⁻¹ * b⁻¹ - c⁻¹ * d⁻¹ = (c * d - a * b) / (a * b * c * d) := by
    field_simp
  have hconj : conj (a + b - a * b * w) = w := by
    simp only [hw, map_sub, map_add, map_mul, map_div₀, conj_eq_inv ha, conj_eq_inv hb,
      conj_eq_inv hc, conj_eq_inv hd, hden]
    field_simp
    ring
  refine ⟨a + b - a * b * w, ?_, ?_⟩
  · rw [mem_lineThrough_iff ha hb hab, hconj]
    ring
  · rw [mem_lineThrough_iff hc hd hcd, hconj]
    have : w * (a * b - c * d) = a + b - c - d := by
      rw [hw, div_mul_cancel₀ _ h']
    linear_combination -this

/-- Two lines through points of the unit circle meet if and only if `a b ≠ c d`, unless they are
the same line. -/
theorem exists_mem_inter_iff (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (hc : ‖c‖ = 1) (hd : ‖d‖ = 1)
    (hab : a ≠ b) (hcd : c ≠ d) (hne : ¬(a = c ∧ b = d)) (hne' : ¬(a = d ∧ b = c)) :
    (∃ z, z ∈ lineThrough a b ∧ z ∈ lineThrough c d) ↔ a * b ≠ c * d := by
  refine ⟨?_, exists_mem_inter ha hb hc hd hab hcd⟩
  rintro ⟨z, h1, h2⟩ hp
  rw [mem_lineThrough_iff ha hb hab] at h1
  rw [mem_lineThrough_iff hc hd hcd] at h2
  have hs : a + b = c + d := by linear_combination -h1 + h2 + conj z * hp
  have hq : (c - a) * (c - b) = 0 := by linear_combination hp - c * hs
  rcases mul_eq_zero.mp hq with h | h
  · exact hne ⟨(sub_eq_zero.mp h).symm, by linear_combination hs + h⟩
  · exact hne' ⟨by linear_combination hs + h, (sub_eq_zero.mp h).symm⟩

/-- Three lines through points of the unit circle, the first two not parallel (`a b ≠ c d`),
pass through one point if and only if a polynomial identity holds. -/
theorem concurrent_iff (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (hc : ‖c‖ = 1) (hd : ‖d‖ = 1)
    (he : ‖e‖ = 1) (hf : ‖f‖ = 1) (hab : a ≠ b) (hcd : c ≠ d) (hef : e ≠ f)
    (h : a * b ≠ c * d) :
    (∃ z, z ∈ lineThrough a b ∧ z ∈ lineThrough c d ∧ z ∈ lineThrough e f) ↔
      (a + b - e - f) * (a * b - c * d) = (a * b - e * f) * (a + b - c - d) := by
  constructor
  · rintro ⟨z, h1, h2, h3⟩
    rw [mem_lineThrough_iff ha hb hab] at h1
    rw [mem_lineThrough_iff hc hd hcd] at h2
    rw [mem_lineThrough_iff he hf hef] at h3
    linear_combination (-(a * b - c * d) + (a * b - e * f)) * h1 + (a * b - c * d) * h3
      - (a * b - e * f) * h2
  · intro hH
    obtain ⟨z, h1, h2⟩ := exists_mem_inter ha hb hc hd hab hcd h
    refine ⟨z, h1, h2, ?_⟩
    rw [mem_lineThrough_iff ha hb hab] at h1
    rw [mem_lineThrough_iff hc hd hcd] at h2
    rw [mem_lineThrough_iff he hf hef]
    have h' : a * b - c * d ≠ 0 := sub_ne_zero.mpr h
    have : (a * b - c * d) * (z + e * f * conj z) = (a * b - c * d) * (e + f) := by
      linear_combination ((a * b - c * d) - (a * b - e * f)) * h1 + (a * b - e * f) * h2 + hH
    exact mul_left_cancel₀ h' this

/-- Two lines through points of the unit circle with `a b ≠ c d` meet in only one point. -/
theorem eq_of_mem_inter (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (hc : ‖c‖ = 1) (hd : ‖d‖ = 1)
    (hab : a ≠ b) (hcd : c ≠ d) (h : a * b ≠ c * d) {z' : ℂ}
    (h1 : z ∈ lineThrough a b) (h2 : z ∈ lineThrough c d)
    (h1' : z' ∈ lineThrough a b) (h2' : z' ∈ lineThrough c d) : z = z' := by
  rw [mem_lineThrough_iff ha hb hab] at h1 h1'
  rw [mem_lineThrough_iff hc hd hcd] at h2 h2'
  have h' : a * b - c * d ≠ 0 := sub_ne_zero.mpr h
  have hc' : conj z = conj z' := by
    have : (a * b - c * d) * conj z = (a * b - c * d) * conj z' := by
      linear_combination h1 - h2 - h1' + h2'
    exact mul_left_cancel₀ h' this
  have := congrArg conj hc'
  simpa using this

end UnitCircle

section Galois

variable {n : ℕ} {ζ ξ : ℂ}

/-- A polynomial with rational coefficients vanishes at one primitive `n`-th root of unity if and
only if it vanishes at every other one: both mean that `Φₙ` divides it. -/
theorem aeval_eq_zero_iff (hn : 0 < n) (hζ : IsPrimitiveRoot ζ n) (hξ : IsPrimitiveRoot ξ n)
    (Q : ℚ[X]) : aeval ζ Q = 0 ↔ aeval ξ Q = 0 := by
  rw [← minpoly.dvd_iff, ← minpoly.dvd_iff, ← cyclotomic_eq_minpoly_rat hζ hn,
    ← cyclotomic_eq_minpoly_rat hξ hn]

theorem pow_eq_pow_iff (hn : 0 < n) (hζ : IsPrimitiveRoot ζ n) (hξ : IsPrimitiveRoot ξ n)
    (i j : ℕ) : ζ ^ i = ζ ^ j ↔ ξ ^ i = ξ ^ j := by
  have := aeval_eq_zero_iff hn hζ hξ (X ^ i - X ^ j)
  simp only [map_sub, map_pow, aeval_X, sub_eq_zero] at this
  exact this

lemma norm_pow_eq_one (hn : 0 < n) (hζ : IsPrimitiveRoot ζ n) (i : ℕ) : ‖ζ ^ i‖ = 1 := by
  rw [norm_pow, hζ.norm'_eq_one hn.ne', one_pow]

/-- **Two chords.** Whether the lines through `ζ^i, ζ^j` and through `ζ^k, ζ^l` meet does not
depend on the choice of the primitive `n`-th root of unity `ζ`. -/
theorem meet_iff_meet (hn : 0 < n) (hζ : IsPrimitiveRoot ζ n) (hξ : IsPrimitiveRoot ξ n)
    {i j k l : ℕ} (hij : ζ ^ i ≠ ζ ^ j) (hkl : ζ ^ k ≠ ζ ^ l)
    (hne : ¬(ζ ^ i = ζ ^ k ∧ ζ ^ j = ζ ^ l)) (hne' : ¬(ζ ^ i = ζ ^ l ∧ ζ ^ j = ζ ^ k)) :
    (∃ z, z ∈ lineThrough (ζ ^ i) (ζ ^ j) ∧ z ∈ lineThrough (ζ ^ k) (ζ ^ l)) ↔
      (∃ z, z ∈ lineThrough (ξ ^ i) (ξ ^ j) ∧ z ∈ lineThrough (ξ ^ k) (ξ ^ l)) := by
  have T := pow_eq_pow_iff hn hζ hξ
  have N := norm_pow_eq_one hn hζ
  have N' := norm_pow_eq_one hn hξ
  rw [exists_mem_inter_iff (N i) (N j) (N k) (N l) hij hkl hne hne',
    exists_mem_inter_iff (N' i) (N' j) (N' k) (N' l) (by simpa only [ne_eq, T] using hij)
      (by simpa only [ne_eq, T] using hkl) (by simpa only [T] using hne)
      (by simpa only [T] using hne')]
  simp only [← pow_add, ne_eq, T]

/-- **Three chords.** Whether the lines through `ζ^i, ζ^j`, through `ζ^k, ζ^l` and through
`ζ^m, ζ^p` pass through one point does not depend on the choice of the primitive `n`-th root of
unity `ζ`. (The first two lines are assumed not to be parallel; parallel lines do not meet for any
choice, by `meet_iff_meet`.) -/
theorem concurrent_iff_concurrent (hn : 0 < n) (hζ : IsPrimitiveRoot ζ n)
    (hξ : IsPrimitiveRoot ξ n) {i j k l m p : ℕ} (hij : ζ ^ i ≠ ζ ^ j) (hkl : ζ ^ k ≠ ζ ^ l)
    (hmp : ζ ^ m ≠ ζ ^ p) (hpar : ζ ^ (i + j) ≠ ζ ^ (k + l)) :
    (∃ z, z ∈ lineThrough (ζ ^ i) (ζ ^ j) ∧ z ∈ lineThrough (ζ ^ k) (ζ ^ l) ∧
        z ∈ lineThrough (ζ ^ m) (ζ ^ p)) ↔
      (∃ z, z ∈ lineThrough (ξ ^ i) (ξ ^ j) ∧ z ∈ lineThrough (ξ ^ k) (ξ ^ l) ∧
        z ∈ lineThrough (ξ ^ m) (ξ ^ p)) := by
  have T := pow_eq_pow_iff hn hζ hξ
  have N := norm_pow_eq_one hn hζ
  have N' := norm_pow_eq_one hn hξ
  let Q : ℚ[X] := (X ^ i + X ^ j - X ^ m - X ^ p) * (X ^ i * X ^ j - X ^ k * X ^ l)
    - (X ^ i * X ^ j - X ^ m * X ^ p) * (X ^ i + X ^ j - X ^ k - X ^ l)
  have hQ := aeval_eq_zero_iff hn hζ hξ Q
  simp only [Q, map_sub, map_mul, map_add, map_pow, aeval_X, sub_eq_zero] at hQ
  have hpar' : ξ ^ (i + j) ≠ ξ ^ (k + l) := by simpa only [ne_eq, T] using hpar
  rw [pow_add, pow_add] at hpar hpar'
  rw [concurrent_iff (N i) (N j) (N k) (N l) (N m) (N p) hij hkl hmp hpar,
    concurrent_iff (N' i) (N' j) (N' k) (N' l) (N' m) (N' p) (by simpa only [ne_eq, T] using hij)
      (by simpa only [ne_eq, T] using hkl) (by simpa only [ne_eq, T] using hmp) hpar', hQ]

/-- One direction of `common_point_iff`. -/
theorem common_point_of (hn : 0 < n) (hζ : IsPrimitiveRoot ζ n) (hξ : IsPrimitiveRoot ξ n)
    (S : Finset (ℕ × ℕ)) (hS : ∀ c ∈ S, ζ ^ c.1 ≠ ζ ^ c.2)
    (hS' : ∀ c ∈ S, ∀ d ∈ S, c ≠ d →
      ¬(ζ ^ c.1 = ζ ^ d.1 ∧ ζ ^ c.2 = ζ ^ d.2) ∧ ¬(ζ ^ c.1 = ζ ^ d.2 ∧ ζ ^ c.2 = ζ ^ d.1))
    (hz : ∃ z, ∀ c ∈ S, z ∈ lineThrough (ζ ^ c.1) (ζ ^ c.2)) :
    ∃ z, ∀ c ∈ S, z ∈ lineThrough (ξ ^ c.1) (ξ ^ c.2) := by
  have T := pow_eq_pow_iff hn hζ hξ
  have N := norm_pow_eq_one hn hζ
  have N' := norm_pow_eq_one hn hξ
  obtain ⟨z, hz⟩ := hz
  by_cases hpair : ∃ c₁ ∈ S, ∃ c₂ ∈ S, c₁ ≠ c₂
  · obtain ⟨c₁, h₁, c₂, h₂, h₁₂⟩ := hpair
    have hmeet := (exists_mem_inter_iff (N _) (N _) (N _) (N _) (hS c₁ h₁) (hS c₂ h₂)
      (hS' c₁ h₁ c₂ h₂ h₁₂).1 (hS' c₁ h₁ c₂ h₂ h₁₂).2).mp ⟨z, hz c₁ h₁, hz c₂ h₂⟩
    have hpar : ζ ^ (c₁.1 + c₁.2) ≠ ζ ^ (c₂.1 + c₂.2) := by rwa [pow_add, pow_add]
    have hpar' : ξ ^ c₁.1 * ξ ^ c₁.2 ≠ ξ ^ c₂.1 * ξ ^ c₂.2 := by
      have : ξ ^ (c₁.1 + c₁.2) ≠ ξ ^ (c₂.1 + c₂.2) := by simpa only [ne_eq, T] using hpar
      rwa [pow_add, pow_add] at this
    have hξ₁ : ξ ^ c₁.1 ≠ ξ ^ c₁.2 := by simpa only [ne_eq, T] using hS c₁ h₁
    have hξ₂ : ξ ^ c₂.1 ≠ ξ ^ c₂.2 := by simpa only [ne_eq, T] using hS c₂ h₂
    obtain ⟨w, hw₁, hw₂⟩ := exists_mem_inter (N' _) (N' _) (N' _) (N' _) hξ₁ hξ₂ hpar'
    refine ⟨w, fun c hc => ?_⟩
    obtain ⟨w', hw₁', hw₂', hw'⟩ := (concurrent_iff_concurrent hn hζ hξ (hS c₁ h₁) (hS c₂ h₂)
      (hS c hc) hpar).mp ⟨z, hz c₁ h₁, hz c₂ h₂, hz c hc⟩
    rwa [eq_of_mem_inter (N' _) (N' _) (N' _) (N' _) hξ₁ hξ₂ hpar' hw₁ hw₂ hw₁' hw₂']
  · push_neg at hpair
    rcases S.eq_empty_or_nonempty with rfl | ⟨c₀, h₀⟩
    · exact ⟨0, by simp⟩
    · refine ⟨ξ ^ c₀.1, fun c hc => ?_⟩
      rw [hpair c hc c₀ h₀]
      exact ⟨0, by simp⟩

/-- **Lines through a common point.** For a set `S` of chords of the regular `n`-gon, written as
pairs of exponents of a primitive `n`-th root of unity, whether all lines of `S` pass through one
point does not depend on the choice of the primitive root. In particular the relabelling
`k ↦ u k` with `u` coprime to `n` maps each intersection point to an intersection point with the
same set of lines through it, and so preserves the number of lines through each point. -/
theorem common_point_iff (hn : 0 < n) (hζ : IsPrimitiveRoot ζ n) (hξ : IsPrimitiveRoot ξ n)
    (S : Finset (ℕ × ℕ)) (hS : ∀ c ∈ S, ζ ^ c.1 ≠ ζ ^ c.2)
    (hS' : ∀ c ∈ S, ∀ d ∈ S, c ≠ d →
      ¬(ζ ^ c.1 = ζ ^ d.1 ∧ ζ ^ c.2 = ζ ^ d.2) ∧ ¬(ζ ^ c.1 = ζ ^ d.2 ∧ ζ ^ c.2 = ζ ^ d.1)) :
    (∃ z, ∀ c ∈ S, z ∈ lineThrough (ζ ^ c.1) (ζ ^ c.2)) ↔
      (∃ z, ∀ c ∈ S, z ∈ lineThrough (ξ ^ c.1) (ξ ^ c.2)) := by
  have T := pow_eq_pow_iff hn hζ hξ
  refine ⟨common_point_of hn hζ hξ S hS hS', common_point_of hn hξ hζ S ?_ ?_⟩
  · intro c hc
    simpa only [ne_eq, T] using hS c hc
  · intro c hc d hd hcd
    simpa only [T] using hS' c hc d hd hcd

/-- The vertices of the regular `n`-gon are the powers of `exp (2πi/n)`. -/
lemma vertex_eq_pow (n k : ℕ) : vertex n k = exp (2 * Real.pi * I / n) ^ k := by
  rw [vertex, ← Complex.exp_nat_mul]
  congr 1
  ring

/-- **The relabelling `k ↦ u k` of the vertices** (the star polygon `{n/u}`), for `u` coprime to
`n`, keeps every incidence between lines and points: the lines through vertex pairs in `S` have a
common point if and only if the lines through the relabelled pairs do. -/
theorem common_point_iff_relabel (hn : 0 < n) {u : ℕ} (hu : u.Coprime n)
    (S : Finset (ℕ × ℕ)) (hS : ∀ c ∈ S, vertex n c.1 ≠ vertex n c.2)
    (hS' : ∀ c ∈ S, ∀ d ∈ S, c ≠ d →
      ¬(vertex n c.1 = vertex n d.1 ∧ vertex n c.2 = vertex n d.2) ∧
        ¬(vertex n c.1 = vertex n d.2 ∧ vertex n c.2 = vertex n d.1)) :
    (∃ z, ∀ c ∈ S, z ∈ lineThrough (vertex n c.1) (vertex n c.2)) ↔
      (∃ z, ∀ c ∈ S, z ∈ lineThrough (vertex n (u * c.1)) (vertex n (u * c.2))) := by
  have hζ := Complex.isPrimitiveRoot_exp n hn.ne'
  have hξ := hζ.pow_of_coprime u hu
  simp only [vertex_eq_pow] at hS hS' ⊢
  simp only [pow_mul]
  exact common_point_iff hn hζ hξ S hS hS'

end Galois

end PolygonLines
