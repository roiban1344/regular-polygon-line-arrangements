import PolygonLines.Enum
import PolygonLines.Table107Data

/-!
# Table 1 of Poonen and Rubinstein as an explicit list

`table107`: every minimal relation of weight at most `12` among roots of unity is a rotation of one of
the 107 relations of `L107`, written with exponents with respect to a primitive 2310th root of unity.

The proof goes up through the classes of `table1`, one prime at a time (`layer_enum`): each class of
relations of weight at most `12` consists of rotations of the lists `L6`, `L30`, `L210`, `L2310`. At
each step the kernel checks that the relations produced by the construction are rotations of the
next list (`Table107Data`). The list `L2310` contains, besides `L107`, one relation of weight 10
that is the sum of two rotations of `R_5`, so it is not minimal.
-/

namespace PolygonLines

open Finset

lemma bounds_of_boundsOK {N : ℕ} {L : List (List ℕ)} (h : boundsOK N L = true) :
    ∀ R ∈ L, 2 ≤ R.length ∧ ∀ e ∈ R, e < N := by
  intro R hR
  simp only [boundsOK, List.all_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
  exact h R hR

lemma sum_toC (u ω : ℂ) (R : List ℕ) : (toC u ω R).sum = u * (R.map (ω ^ ·)).sum := by
  unfold toC
  rw [Multiset.map_coe, Multiset.sum_coe]
  induction R with
  | nil => simp
  | cons e R ih => simp [ih, mul_add]

variable {ω : ℂ}

theorem class6_enum (h3 : ω ^ 3 = -1) {S : Multiset ℂ} (hS : Class6 ω S) :
    ∃ R ∈ L6, ∃ u, S = toC u ω R := by
  rcases hS with ⟨u, rfl⟩ | ⟨v, f, hSf, hf⟩
  · exact ⟨[0, 3], by simp [L6], u, by simp [toC, h3]; rfl⟩
  · refine ⟨[0, 2, 4], by simp [L6], v, ?_⟩
    have h : ∀ b ∈ range 3, f b = {v} := fun b hb =>
      (hf b hb).resolve_right (by rintro ⟨T, hT, -⟩; exact hT)
    rw [hSf, sum_congr rfl (fun b hb => by rw [h b hb])]
    simp [toC, sum_range_succ, ← pow_mul]
    rfl

theorem class30_enum (h1 : ω ^ 30 = 1) (h2 : ω ^ 15 = -1) {S : Multiset ℂ} (hS : Class30 ω S)
    (hw : Multiset.card S ≤ 12) : ∃ R ∈ L30, ∃ u, S = toC u ω R := by
  have h6 : (ω ^ 5) ^ 3 = -1 := by rw [← pow_mul]; exact h2
  refine exists_of_certCheck h1 cert30_ok ?_
  rcases hS with hS | hS
  · obtain ⟨R, hR, u, rfl⟩ := class6_enum h6 hS
    exact ⟨R.map (5 * ·), List.mem_append_left _ (List.mem_map.mpr ⟨R, hR, rfl⟩), u, toC_lift 5 R⟩
  · obtain ⟨R, hR, v, rfl⟩ := layer_enum (M := 30) (N := 6) (p := 5) (by norm_num) (by norm_num)
      h1 h2 (bounds_of_boundsOK L6_ok) (fun T hT _ => class6_enum h6 hT) hS hw
    rw [D30_eq] at hR
    exact ⟨R, List.mem_append_right _ hR, v, rfl⟩

theorem class210_enum (h1 : ω ^ 210 = 1) (h2 : ω ^ 105 = -1) {S : Multiset ℂ}
    (hS : Class210 ω S) (hw : Multiset.card S ≤ 12) : ∃ R ∈ L210, ∃ u, S = toC u ω R := by
  have h1' : (ω ^ 7) ^ 30 = 1 := by rw [← pow_mul]; exact h1
  have h2' : (ω ^ 7) ^ 15 = -1 := by rw [← pow_mul]; exact h2
  refine exists_of_certCheck h1 cert210_ok ?_
  rcases hS with hS | hS
  · obtain ⟨R, hR, u, rfl⟩ := class30_enum h1' h2' hS hw
    exact ⟨R.map (7 * ·), List.mem_append_left _ (List.mem_map.mpr ⟨R, hR, rfl⟩), u, toC_lift 7 R⟩
  · obtain ⟨R, hR, v, rfl⟩ := layer_enum (M := 210) (N := 30) (p := 7) (by norm_num) (by norm_num)
      h1 h2 (bounds_of_boundsOK L30_ok) (fun T hT hTw => class30_enum h1' h2' hT hTw) hS hw
    rw [D210_eq] at hR
    exact ⟨R, List.mem_append_right _ hR, v, rfl⟩

theorem class2310_enum (h1 : ω ^ 2310 = 1) (h2 : ω ^ 1155 = -1) {S : Multiset ℂ}
    (hS : Class2310 ω S) (hw : Multiset.card S ≤ 12) : ∃ R ∈ L2310, ∃ u, S = toC u ω R := by
  have h1' : (ω ^ 11) ^ 210 = 1 := by rw [← pow_mul]; exact h1
  have h2' : (ω ^ 11) ^ 105 = -1 := by rw [← pow_mul]; exact h2
  refine exists_of_certCheck h1 cert2310_ok ?_
  rcases hS with hS | hS
  · obtain ⟨R, hR, u, rfl⟩ := class210_enum h1' h2' hS hw
    exact ⟨R.map (11 * ·), List.mem_append_left _ (List.mem_map.mpr ⟨R, hR, rfl⟩), u,
      toC_lift 11 R⟩
  · obtain ⟨R, hR, v, rfl⟩ := layer_enum (M := 2310) (N := 210) (p := 11) (by norm_num)
      (by norm_num) h1 h2 (bounds_of_boundsOK L210_ok)
      (fun T hT hTw => class210_enum h1' h2' hT hTw) hS hw
    rw [D2310_eq] at hR
    exact ⟨R, List.mem_append_right _ hR, v, rfl⟩

lemma neg_one_of_primitive_2310 (hω : IsPrimitiveRoot ω 2310) : ω ^ 1155 = -1 :=
  (hω.pow (by norm_num) (show 2310 = 1155 * 2 by norm_num)).eq_neg_one_of_two_right

/-- **Table 1 of Poonen and Rubinstein.** Every minimal relation of weight at most `12` among roots
of unity is a rotation of one of the 107 relations of `L107`. -/
theorem table107 (hω : IsPrimitiveRoot ω 2310) {S : Multiset ℂ} (hS : IsMinimal S)
    (hroot : ∀ z ∈ S, ∃ n, 0 < n ∧ z ^ n = 1) (hw : Multiset.card S ≤ 12) :
    ∃ R ∈ L107, ∃ u, S = toC u ω R := by
  obtain ⟨R, hR, u, rfl⟩ := class2310_enum hω.pow_eq_one (neg_one_of_primitive_2310 hω)
    (table1 hω hS hroot hw) hw
  rcases List.mem_append.mp hR with hR | hR
  · exact ⟨R, hR, u, rfl⟩
  · rw [List.mem_singleton] at hR
    subst hR
    exfalso
    have hle : toC u ω [0, 462, 924, 1386, 1848] ≤ toC u ω X10 :=
      Multiset.map_le_map (Multiset.coe_le.mpr (List.Sublist.subperm (by decide)))
    have hsum : (toC u ω [0, 462, 924, 1386, 1848]).sum = 0 := by
      have h5 : IsPrimitiveRoot (ω ^ 462) 5 := hω.pow (by norm_num) (by norm_num)
      have := h5.geom_sum_eq_zero (by norm_num)
      simp only [sum_range_succ, sum_range_zero, ← pow_mul] at this
      rw [sum_toC]
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
      norm_num at this
      simp only [pow_zero, add_zero]
      linear_combination u * this
    rcases hS.2.2 _ hle hsum with h | h
    · have := congrArg Multiset.card h
      simp at this
    · have := congrArg Multiset.card h
      simp [X10] at this

end PolygonLines
