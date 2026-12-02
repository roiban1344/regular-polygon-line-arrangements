import PolygonLines.Search3Defs
import Mathlib.Tactic

/-!
# Digits of the packed states

The positions and boxes of a search state are packed in a natural number, digit by digit. Adding
`v b^i` to a number whose digit `i` has room for `v` changes only that digit (`digit_add_self`,
`digit_add_ne`); and replacing a digit changes only that digit (`digit_replace`).
-/

namespace PolygonLines.S3

/-- The digit `i` of `N` in base `b`. -/
def digit (b N i : ℕ) : ℕ := N / b ^ i % b

lemma pos_eq_digit (P r : ℕ) : pos P r = digit W P r := rfl

lemma blo_eq_digit (B b : ℕ) : blo B b = digit V B (2 * b) := rfl

lemma bhi_eq_digit (B b : ℕ) : bhi B b = digit V B (2 * b + 1) := rfl

lemma digit_add_self {b N i v : ℕ} (hb : 0 < b) (h : digit b N i + v < b) :
    digit b (N + v * b ^ i) i = digit b N i + v := by
  unfold digit at *
  have hp : 0 < b ^ i := pow_pos hb i
  rw [Nat.add_mul_div_right _ _ hp, Nat.add_mod, Nat.mod_eq_of_lt (show v < b by omega),
    Nat.mod_eq_of_lt h]

/-- With room in digit `i`, adding `v b^i` does not carry: `(N + v b^i) / b^(i+1) = N / b^(i+1)`. -/
lemma add_div_succ {b N i v : ℕ} (hb : 0 < b) (h : digit b N i + v < b) :
    (N + v * b ^ i) / b ^ (i + 1) = N / b ^ (i + 1) := by
  unfold digit at h
  have hp : 0 < b ^ i := pow_pos hb i
  rw [pow_succ, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul, Nat.add_mul_div_right _ _ hp]
  have e := Nat.div_add_mod (N / b ^ i) b
  set q := N / b ^ i
  rw [show q + v = (q % b + v) + b * (q / b) by omega, Nat.add_mul_div_left _ _ hb,
    Nat.div_eq_of_lt h, zero_add]

lemma digit_add_ne {b N i j v : ℕ} (hb : 0 < b) (h : digit b N i + v < b) (hij : j ≠ i) :
    digit b (N + v * b ^ i) j = digit b N j := by
  rcases Nat.lt_or_gt_of_ne hij with hj | hj
  · -- below: the added part is a multiple of `b^(j+1)`
    unfold digit
    have hp : 0 < b ^ j := pow_pos hb j
    obtain ⟨k, rfl⟩ : ∃ k, i = j + 1 + k := ⟨i - (j + 1), by omega⟩
    rw [show v * b ^ (j + 1 + k) = (v * b ^ k * b) * b ^ j by ring, Nat.add_mul_div_right _ _ hp,
      Nat.add_mul_mod_self_right]
  · -- above: no carry past digit `i`
    unfold digit
    obtain ⟨k, rfl⟩ : ∃ k, j = i + 1 + k := ⟨j - (i + 1), by omega⟩
    rw [pow_add, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul, add_div_succ hb h]

lemma digit_lt {b N i : ℕ} (hb : 0 < b) : digit b N i < b := Nat.mod_lt _ hb

/-- Clearing digit `i`: `N - d b^i` has digit `i` zero and the other digits of `N`. -/
lemma digit_clear {b N i : ℕ} (hb : 0 < b) :
    digit b N i * b ^ i ≤ N ∧ digit b (N - digit b N i * b ^ i) i = 0 ∧
      ∀ j ≠ i, digit b (N - digit b N i * b ^ i) j = digit b N j := by
  set d := digit b N i with hd
  have hp : 0 < b ^ i := pow_pos hb i
  have hle : d * b ^ i ≤ N := by
    calc d * b ^ i = (N / b ^ i % b) * b ^ i := rfl
      _ ≤ (N / b ^ i) * b ^ i := Nat.mul_le_mul_right _ (Nat.mod_le _ _)
      _ ≤ N := Nat.div_mul_le_self _ _
  set M := N - d * b ^ i with hM
  have hN : N = M + d * b ^ i := (Nat.sub_add_cancel hle).symm
  have h0 : digit b M i = 0 := by
    have e1 : N / b ^ i = M / b ^ i + d := by rw [hN, Nat.add_mul_div_right _ _ hp]
    have e2 : N / b ^ i % b = d := rfl
    unfold digit
    have e3 := Nat.div_add_mod (N / b ^ i) b
    have : M / b ^ i = b * (N / b ^ i / b) := by omega
    rw [this, Nat.mul_mod_right]
  refine ⟨hle, h0, fun j hj => ?_⟩
  have := digit_add_ne (N := M) (v := d) (j := j) hb (by rw [h0, zero_add]; exact digit_lt hb) hj
  rw [← hN] at this
  exact this.symm

/-- Replacing digit `i` by `d'`. -/
lemma digit_replace {b N i d' : ℕ} (hb : 0 < b) (hd' : d' < b) :
    digit b (N - digit b N i * b ^ i + d' * b ^ i) i = d' ∧
      ∀ j ≠ i, digit b (N - digit b N i * b ^ i + d' * b ^ i) j = digit b N j := by
  obtain ⟨-, h0, hj⟩ := digit_clear (N := N) (i := i) hb
  refine ⟨?_, fun j hji => ?_⟩
  · rw [digit_add_self hb (by rw [h0]; omega), h0, zero_add]
  · rw [digit_add_ne hb (by rw [h0]; omega) hji, hj j hji]

end PolygonLines.S3
