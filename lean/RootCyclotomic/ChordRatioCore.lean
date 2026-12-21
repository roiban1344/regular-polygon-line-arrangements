import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic

/-!
# Finite-field separation of unequal squared chord lengths

This is the finite part of the chord-ratio argument (Paper XI).
The 420th-root reduction from trigonometric relations is a separate input.
-/

namespace PaperXI.ChordRatio

def conductor : ℕ := 420
def prime : ℕ := 1000002361
def root : ZMod prime := 132031079

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_isPrime : Nat.Prime prime := by
  norm_num [prime]

def chordSquare (k : ℕ) : ZMod prime :=
  2 - root ^ (k % conductor) - root ^ ((conductor - k % conductor) % conductor)

def moving (u k : ℕ) : Bool :=
  let j := u * k % conductor
  !(j == k || j == (conductor - k) % conductor)

def movingIndices (u : ℕ) : List ℕ :=
  ((List.range 210).map Nat.succ).filter (moving u)

def scaling (u k : ℕ) : ZMod prime :=
  chordSquare (u * k) * (chordSquare k)⁻¹

def representatives : List ℕ :=
  ((List.range 210).filter fun u => u.gcd conductor == 1)

theorem root_power : root ^ conductor = 1 := by decide +kernel

theorem smaller_powers :
    root ^ (conductor / 2) ≠ 1 ∧
    root ^ (conductor / 3) ≠ 1 ∧
    root ^ (conductor / 5) ≠ 1 ∧
    root ^ (conductor / 7) ≠ 1 := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem chord_nonzero : ∀ k ∈ (List.range 209).map Nat.succ ++ [210],
    chordSquare k ≠ 0 := by decide +kernel


theorem representative_list : representatives = [1, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 121, 127, 131, 137, 139, 143, 149, 151, 157, 163, 167, 169, 173, 179, 181, 187, 191, 193, 197, 199, 209] :=
  by decide +kernel

theorem checked_count : (representatives.map fun u => (movingIndices u).length).sum = 8976 :=
  by decide +kernel

theorem root_order : orderOf root = conductor := by
  apply orderOf_eq_of_pow_and_pow_div_prime (by decide) root_power
  intro q hq hd
  have hf : q ∈ conductor.primeFactors := Nat.mem_primeFactors.mpr ⟨hq, hd, by decide⟩
  have hfactor : conductor.primeFactors = {2, 3, 5, 7} := by decide +kernel
  rw [hfactor] at hf
  simp only [Finset.mem_insert, Finset.mem_singleton] at hf
  rcases hf with rfl | rfl | rfl | rfl
  · exact smaller_powers.1
  · exact smaller_powers.2.1
  · exact smaller_powers.2.2.1
  · exact smaller_powers.2.2.2


#print axioms prime_isPrime
#print axioms root_order
#print axioms chord_nonzero
#print axioms checked_count

end PaperXI.ChordRatio
