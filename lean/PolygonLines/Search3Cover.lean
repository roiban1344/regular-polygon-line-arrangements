import PolygonLines.Search3Defs
import Mathlib.Data.List.Basic

/-!
# Covering the leaves of the search with kernel checks

The search of `Search3Defs` is checked by the kernel in pieces (`S3Data`): at a few nodes the list
of children is given explicitly (`children J st r = [...]`), and below them groups of subtrees are
checked at once (`checkLeaves`). This file combines such checks: every leaf of the search for a
family is either kept (a candidate piece) or certified empty by a Farkas certificate (`Cov`).
-/

namespace PolygonLines.S3

/-- A leaf is kept or certified empty. -/
def Good (kept : List Nat) (P : Nat) : Prop := P ∈ kept ∨ ∃ c, farkas P c = true

/-- All leaves below `st` are good. -/
def Cov (J kept rs : List Nat) (st : St) : Prop := ∀ P ∈ leaves J rs st, Good kept P

lemma checkLeaves_spec : ∀ {Ps : List Nat} {cs : List (List Nat)} {k : List Nat},
    checkLeaves Ps cs = some k → ∀ P ∈ Ps, P ∈ k ∨ ∃ c, farkas P c = true
  | [], [], _, _ => by simp
  | P :: Ps, c :: cs, k, h => by
    unfold checkLeaves at h
    cases hr : checkLeaves Ps cs with
    | none => simp [hr] at h
    | some k' =>
      simp only [hr] at h
      have ih := checkLeaves_spec hr
      intro Q hQ
      rcases List.mem_cons.mp hQ with rfl | hQ
      · cases hc : c.isEmpty
        · simp only [hc, Bool.cond_false] at h
          cases hf : farkas Q c
          · simp [hf] at h
          · exact Or.inr ⟨c, hf⟩
        · simp only [hc, Bool.cond_true, Option.some.injEq] at h
          exact Or.inl (h ▸ List.mem_cons_self)
      · rcases ih Q hQ with h' | h'
        · left
          cases hc : c.isEmpty
          · simp only [hc, Bool.cond_false] at h
            cases hf : farkas P c
            · simp [hf] at h
            · simp only [hf, Bool.cond_true, Option.some.injEq] at h
              exact h ▸ h'
          · simp only [hc, Bool.cond_true, Option.some.injEq] at h
            exact h ▸ List.mem_cons_of_mem _ h'
        · exact Or.inr h'
  | [], _ :: _, _, h => by simp [checkLeaves] at h
  | _ :: _, [], _, h => by simp [checkLeaves] at h

/-- A group of subtrees checked at once. -/
lemma cov_chunk {J rs : List Nat} {sts : List St} {certs : List (List Nat)} {k kept : List Nat}
    (h : checkLeaves (sts.flatMap (leaves J rs)) certs = some k) (hk : ∀ P ∈ k, P ∈ kept) :
    ∀ st ∈ sts, Cov J kept rs st := by
  intro st hst P hP
  rcases checkLeaves_spec h P (List.mem_flatMap.mpr ⟨st, hst, hP⟩) with h' | h'
  · exact Or.inl (hk P h')
  · exact Or.inr h'

/-- A node whose children are given explicitly. -/
lemma cov_split {J rs kept : List Nat} {r : Nat} {st : St} {lit : List St}
    (h : children J st r = lit) (hc : ∀ c ∈ lit, Cov J kept rs c) : Cov J kept (r :: rs) st := by
  intro P hP
  simp only [leaves, h, List.mem_flatMap] at hP
  obtain ⟨c, hc', hP⟩ := hP
  exact hc c hc' P hP

lemma cov_of_forall {J rs kept : List Nat} {lit : List St} (h : List.Forall (Cov J kept rs) lit) :
    ∀ c ∈ lit, Cov J kept rs c := List.forall_iff_forall_mem.mp h

end PolygonLines.S3
