import Mathlib.Tactic

/-!
# The exceptional five-direction case: short hexagonal chains

A unit step in one of six directions is recorded by its formal integer counts
in two adjacent directions. The identities for the other four directions are
the addition and subtraction identities of an equilateral triangle.
The finite theorem below is the common-proper-resultant table of §6.2.
-/

namespace HexagonChains

/-- Formal counts in the two adjacent directions, in circular order. -/
def direction (i : Fin 6) : ℤ × ℤ :=
  match i.val with
  | 0 => (1, 0)
  | 1 => (0, 1)
  | 2 => (-1, 1)
  | 3 => (-1, 0)
  | 4 => (0, -1)
  | _ => (1, -1)

def resultant (steps : List (Fin 6)) : ℤ × ℤ :=
  ((steps.map fun i => (direction i).1).sum,
   (steps.map fun i => (direction i).2).sum)

/-- The resultants of the nonempty proper sublists, preserving multiplicity. -/
def properResultants (steps : List (Fin 6)) : List (ℤ × ℤ) :=
  (steps.sublists.filter fun s => 0 < s.length && s.length < steps.length).map resultant

def good (steps : List (Fin 6)) : Prop :=
  (0, 0) ∉ properResultants steps →
  (resultant steps = (1, 0) → (0, 1) ∈ properResultants steps) ∧
  (resultant steps = (1, 1) → (1, 0) ∈ properResultants steps) ∧
  (resultant steps = (2, 0) → (1, 0) ∈ properResultants steps)

instance (steps : List (Fin 6)) : Decidable (good steps) := by
  unfold good
  infer_instance

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem all_short :
    ∀ a b : Fin 6, ∀ c d : Option (Fin 6),
      good ([a,b] ++ c.toList ++ d.toList) := by
  intro a b
  fin_cases a <;> fin_cases b <;> decide +kernel

/-- Identifies a proper subchain with a prescribed resultant in each of the
three normalized nonzero two-step cases. -/
theorem common_proper_resultant (steps : List (Fin 6))
    (hmin : 2 ≤ steps.length) (hmax : steps.length ≤ 4) : good steps := by
  match steps with
  | [] => simp at hmin
  | [_] => simp at hmin
  | [a,b] => exact all_short a b none none
  | [a,b,c] => exact all_short a b (some c) none
  | [a,b,c,d] => exact all_short a b (some c) (some d)
  | a::b::c::d::e::rest => simp at hmax; omega

/-- Every member of the resultant table is realized by a nonempty
proper subchain of the original sequence. -/
theorem proper_resultant_exists (steps : List (Fin 6)) (r : ℤ × ℤ)
    (h : r ∈ properResultants steps) :
    ∃ s : List (Fin 6), s.Sublist steps ∧ 0 < s.length ∧
      s.length < steps.length ∧ resultant s = r := by
  simp only [properResultants, List.mem_map, List.mem_filter, Bool.and_eq_true,
    decide_eq_true_eq, List.mem_sublists] at h
  obtain ⟨s, ⟨hs, hp, hl⟩, hr⟩ := h
  exact ⟨s, hs, hp, hl, hr⟩

/-- All groups with the same normalized resultant have a common nonzero
proper resultant. In the five-group case these shorter chains close after
the five rotations of a regular pentagon. -/
theorem groups_common_resultant {I : Type*} (groups : I → List (Fin 6))
    (F : ℤ × ℤ) (hF : F = (1, 0) ∨ F = (1, 1) ∨ F = (2, 0))
    (hmin : ∀ i, 2 ≤ (groups i).length) (hmax : ∀ i, (groups i).length ≤ 4)
    (hzero : ∀ i, (0, 0) ∉ properResultants (groups i))
    (heq : ∀ i, resultant (groups i) = F) :
    ∃ r : ℤ × ℤ, r ≠ (0, 0) ∧ ∀ i, ∃ s : List (Fin 6),
      s.Sublist (groups i) ∧ 0 < s.length ∧
      s.length < (groups i).length ∧ resultant s = r := by
  rcases hF with hF | hF | hF
  · refine ⟨(0, 1), by decide, fun i => proper_resultant_exists _ _ ?_⟩
    exact (common_proper_resultant _ (hmin i) (hmax i) (hzero i)).1 ((heq i).trans hF)
  · refine ⟨(1, 0), by decide, fun i => proper_resultant_exists _ _ ?_⟩
    exact (common_proper_resultant _ (hmin i) (hmax i) (hzero i)).2.1 ((heq i).trans hF)
  · refine ⟨(1, 0), by decide, fun i => proper_resultant_exists _ _ ?_⟩
    exact (common_proper_resultant _ (hmin i) (hmax i) (hzero i)).2.2 ((heq i).trans hF)

#print axioms common_proper_resultant
#print axioms proper_resultant_exists
#print axioms groups_common_resultant

end HexagonChains
