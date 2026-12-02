import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.Polynomial.Degree.SmallDegree
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Nat.Choose.Cast

/-!
# Functions on `ℕ` given by polynomials of bounded degree

`PolyLe k f`: there is a polynomial over `ℚ` of degree at most `k` whose values at `t = 0, 1, 2, …` are
`f t`. Such functions are closed under sums, differences and products, and one that vanishes at
`t = 0, …, k` vanishes everywhere (`PolyLe.eq_zero`).
-/

namespace PolygonLines.QP

open Polynomial

/-- `f` is given by a polynomial of degree at most `k`. -/
def PolyLe (k : ℕ) (f : ℕ → ℤ) : Prop :=
  ∃ p : ℚ[X], p.natDegree ≤ k ∧ ∀ t : ℕ, (f t : ℚ) = p.eval (t : ℚ)

namespace PolyLe

variable {k l : ℕ} {f g : ℕ → ℤ}

lemma mono (h : PolyLe k f) (hkl : k ≤ l) : PolyLe l f := by
  obtain ⟨p, hp, he⟩ := h
  exact ⟨p, hp.trans hkl, he⟩

lemma congr (h : PolyLe k f) (hfg : ∀ t, f t = g t) : PolyLe k g := by
  obtain ⟨p, hp, he⟩ := h
  exact ⟨p, hp, fun t => by rw [← hfg, he]⟩

lemma const (c : ℤ) : PolyLe 0 (fun _ => c) := ⟨C (c : ℚ), by simp, fun t => by simp⟩

lemma lin (a b : ℤ) : PolyLe 1 (fun t => a * t + b) :=
  ⟨C (a : ℚ) * X + C (b : ℚ), natDegree_linear_le, fun t => by simp⟩

lemma add (hf : PolyLe k f) (hg : PolyLe k g) : PolyLe k (fun t => f t + g t) := by
  obtain ⟨p, hp, he⟩ := hf
  obtain ⟨q, hq, hq'⟩ := hg
  exact ⟨p + q, (natDegree_add_le _ _).trans (max_le hp hq), fun t => by simp [he, hq']⟩

lemma neg (hf : PolyLe k f) : PolyLe k (fun t => -f t) := by
  obtain ⟨p, hp, he⟩ := hf
  exact ⟨-p, by rwa [natDegree_neg], fun t => by simp [he]⟩

lemma sub (hf : PolyLe k f) (hg : PolyLe k g) : PolyLe k (fun t => f t - g t) := by
  have := add hf (neg hg)
  exact this.congr (fun t => by ring)

lemma mul (hf : PolyLe k f) (hg : PolyLe l g) : PolyLe (k + l) (fun t => f t * g t) := by
  obtain ⟨p, hp, he⟩ := hf
  obtain ⟨q, hq, hq'⟩ := hg
  exact ⟨p * q, natDegree_mul_le.trans (Nat.add_le_add hp hq), fun t => by simp [he, hq']⟩

lemma cmul (c : ℤ) (hf : PolyLe k f) : PolyLe k (fun t => c * f t) :=
  (mul (const c) hf).congr (fun t => rfl) |>.mono (by omega)

lemma sum {ι : Type*} (s : Finset ι) {F : ι → ℕ → ℤ} (h : ∀ i ∈ s, PolyLe k (F i)) :
    PolyLe k (fun t => ∑ i ∈ s, F i t) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ((const 0).mono (Nat.zero_le _)).congr (fun t => by simp)
  | insert a s ha ih =>
    have h1 := h a (Finset.mem_insert_self a s)
    have h2 := ih (fun i hi => h i (Finset.mem_insert_of_mem hi))
    exact (add h1 h2).congr (fun t => by rw [Finset.sum_insert ha])

lemma list_sum {α : Type*} (l : List α) {F : α → ℕ → ℤ} (h : ∀ a ∈ l, PolyLe k (F a)) :
    PolyLe k (fun t => (l.map (fun a => F a t)).sum) := by
  induction l with
  | nil => exact ((const 0).mono (Nat.zero_le _)).congr (fun t => by simp)
  | cons a l ih =>
    have h1 := h a (List.mem_cons_self ..)
    have h2 := ih (fun b hb => h b (List.mem_cons_of_mem _ hb))
    exact (add h1 h2).congr (fun t => by simp)

/-- `m(m-1)/2` for a linear `m ≥ 0`. -/
lemma choose_two {a b : ℤ} (hm : ∀ t : ℕ, 0 ≤ a * t + b) :
    PolyLe 2 (fun t => (((a * t + b).toNat.choose 2 : ℕ) : ℤ)) := by
  refine ⟨C ((1 : ℚ) / 2) * ((C (a : ℚ) * X + C (b : ℚ)) * (C (a : ℚ) * X + C (b : ℚ) - 1)), ?_, ?_⟩
  · refine (natDegree_C_mul_le _ _).trans (natDegree_mul_le.trans ?_)
    have h1 : (C (a : ℚ) * X + C (b : ℚ)).natDegree ≤ 1 := natDegree_linear_le
    have h2 : (C (a : ℚ) * X + C (b : ℚ) - 1).natDegree ≤ 1 :=
      (natDegree_sub_le _ _).trans (max_le h1 (by simp))
    omega
  · intro t
    have h := hm t
    have e : (((a * t + b).toNat : ℕ) : ℤ) = a * t + b := Int.toNat_of_nonneg h
    rw [Int.cast_natCast, Nat.cast_choose_two]
    have e' : (((a * t + b).toNat : ℕ) : ℚ) = (a : ℚ) * t + b := by exact_mod_cast e
    rw [e']
    simp; ring

lemma cast_choose_three (m : ℕ) : (m.choose 3 : ℚ) = m * (m - 1) * (m - 2) / 6 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.choose_succ_succ', Nat.cast_add, ih, Nat.cast_choose_two]
    push_cast; ring

/-- `C(m, 3)` for a linear `m ≥ 0`. -/
lemma choose_three {a b : ℤ} (hm : ∀ t : ℕ, 0 ≤ a * t + b) :
    PolyLe 3 (fun t => (((a * t + b).toNat.choose 3 : ℕ) : ℤ)) := by
  have hl := lin a b
  have h3 := ((hl.mul (hl.sub ((const 1).mono (Nat.zero_le _)))).mul
    (hl.sub ((const 2).mono (Nat.zero_le _))))
  obtain ⟨p, hp, he⟩ := h3
  refine ⟨C ((1 : ℚ) / 6) * p, (natDegree_C_mul_le _ _).trans (by simpa using hp), fun t => ?_⟩
  have e : (((a * t + b).toNat : ℕ) : ℚ) = (a : ℚ) * t + b := by exact_mod_cast Int.toNat_of_nonneg (hm t)
  rw [eval_mul, eval_C, ← he t, Int.cast_natCast, cast_choose_three, e]
  push_cast; ring

/-- **A polynomial of degree at most `k` vanishing at `0, …, k` vanishes.** -/
theorem eq_zero (h : PolyLe k f) (h0 : ∀ t ≤ k, f t = 0) (t : ℕ) : f t = 0 := by
  obtain ⟨p, hp, he⟩ := h
  have hz : p = 0 := by
    apply eq_zero_of_natDegree_lt_card_of_eval_eq_zero p (f := fun i : Fin (k + 1) => ((i : ℕ) : ℚ))
    · intro i j hij
      have : ((i : ℕ) : ℚ) = ((j : ℕ) : ℚ) := hij
      exact Fin.ext (by exact_mod_cast this)
    · intro i; rw [← he, h0 i (by omega)]; simp
    · simp; omega
  have := he t
  rw [hz, eval_zero] at this
  exact_mod_cast this

end PolyLe

end PolygonLines.QP
