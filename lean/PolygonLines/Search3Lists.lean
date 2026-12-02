import PolygonLines.Search3Bounds

/-!
# The list functions of the search as the usual ones
-/

namespace PolygonLines.S3

lemma memN_iff (a : ℕ) (l : List ℕ) : memN a l = true ↔ a ∈ l := by
  induction l with
  | nil => simp [memN]
  | cons b l ih => rw [memN, Bool.or_eq_true, nbeq, decide_eq_true_eq, ih, List.mem_cons]

lemma mem_dedupN {a : ℕ} {l : List ℕ} : a ∈ dedupN l ↔ a ∈ l := by
  induction l with
  | nil => simp [dedupN]
  | cons b l ih =>
    unfold dedupN
    by_cases h : memN b l = true
    · rw [h, cond_true, ih, List.mem_cons]
      rw [memN_iff] at h
      constructor
      · exact Or.inr
      · rintro (rfl | h') <;> assumption
    · rw [Bool.not_eq_true] at h
      rw [h, cond_false, List.mem_cons, ih, List.mem_cons]

lemma eraseN_eq (a : ℕ) (l : List ℕ) : eraseN a l = l.erase a := by
  induction l with
  | nil => rfl
  | cons b l ih =>
    unfold eraseN
    rw [nbeq]
    by_cases h : a = b
    · subst h; simp
    · simp [h, ih, List.erase_cons, Ne.symm h]

lemma getN_eq (d : ℕ) : ∀ (l : List ℕ) (i : ℕ), getN d l i = l.getD i d
  | [], _ => rfl
  | _ :: _, 0 => rfl
  | _ :: l, i + 1 => by simp [getN, getN_eq d l i]

lemma getL_eq : ∀ (l : List (List ℕ)) (i : ℕ), getL l i = l.getD i []
  | [], _ => rfl
  | _ :: _, 0 => rfl
  | _ :: l, i + 1 => by simp [getL, getL_eq l i]

lemma setN_eq (x : ℕ) : ∀ (l : List ℕ) (i : ℕ), setN x l i = l.set i x
  | [], _ => rfl
  | _ :: _, 0 => rfl
  | _ :: l, i + 1 => by simp [setN, setN_eq x l i]

lemma setL_eq (x : List ℕ) : ∀ (l : List (List ℕ)) (i : ℕ), setL x l i = l.set i x
  | [], _ => rfl
  | _ :: _, 0 => rfl
  | _ :: l, i + 1 => by simp [setL, setL_eq x l i]

lemma range'_eq : ∀ n, range' n = List.range n
  | 0 => rfl
  | n + 1 => by rw [range', range'_eq n, List.range_succ]

lemma flatMapN_eq {α : Type} (f : ℕ → List α) : ∀ l, flatMapN f l = l.flatMap f
  | [] => rfl
  | a :: l => by simp [flatMapN, flatMapN_eq f l]

lemma filterMapN_eq {α : Type} (f : ℕ → Option α) : ∀ l, filterMapN f l = l.filterMap f
  | [] => rfl
  | a :: l => by
    unfold filterMapN
    cases h : f a <;> simp [h, filterMapN_eq f l, List.filterMap_cons]

lemma omask_bit : ∀ (l : List ℕ) (b : ℕ), omask l / 2 ^ b % 2 = if l.getD b 0 = 0 then 0 else 1
  | [], b => by simp [omask]
  | o :: l, 0 => by
    simp only [omask, nbeq, nadd, nmul, cond_eq_ite, pow_zero, Nat.div_one, List.getD_cons_zero]
    split_ifs <;> omega
  | o :: l, b + 1 => by
    have ih := omask_bit l b
    simp only [omask, nbeq, nadd, nmul, cond_eq_ite, List.getD_cons_succ]
    rw [pow_succ', ← Nat.div_div_eq_div_mul]
    have : ((if o = 0 then 0 else 1) + 2 * omask l) / 2 = omask l := by split_ifs <;> omega
    rw [this, ih]

end PolygonLines.S3
