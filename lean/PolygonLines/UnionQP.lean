import PolygonLines.QPFlat
import PolygonLines.UnionCount

/-!
# The closed formula of a union on a progression

If every flat of the counting data passes `qpOK` for the step `T`, then for every `ρ > 0` the closed
formula `unionFn u es is (T t + ρ)` is a polynomial in `t` of degree at most `2` (`polyLe_unionFn`).
-/

namespace PolygonLines.FL

open PolygonLines.QP

/-- The check of the counting data of the closure elements and the isolated points. -/
def qpAll (d T : ℕ) (es is : List CntEntry) : Bool :=
  es.all (fun e => !(e.kind == 2) || (qpOK d T e.W && qpOK d T e.WH)) &&
  is.all (fun e => !(e.kind == 2) || qpOK d T e.W)

lemma polyLe_entVal {d T : ℕ} {e : CntEntry} (h : (!(e.kind == 2) || (qpOK d T e.W && qpOK d T e.WH)) = true)
    {ρ : ℕ} (hρ : 0 < ρ) : PolyLe 2 (fun t => entVal d e (T * t + ρ)) := by
  unfold entVal
  by_cases hk : e.kind = 2
  · simp only [hk, beq_self_eq_true, Bool.not_true, Bool.false_or, Bool.and_eq_true] at h
    simp only [hk, if_true]
    exact (polyLe_cntFn h.1 hρ).sub (polyLe_cntFn h.2 hρ)
  · simp only [hk, if_false]
    exact (PolyLe.const 0).mono (Nat.zero_le _)

lemma polyLe_isoVal {d T : ℕ} {e : CntEntry} (h : (!(e.kind == 2) || qpOK d T e.W) = true)
    {ρ : ℕ} (hρ : 0 < ρ) : PolyLe 2 (fun t => isoVal d e (T * t + ρ)) := by
  unfold isoVal
  by_cases hk : e.kind = 2
  · simp only [hk, beq_self_eq_true, Bool.not_true, Bool.false_or] at h
    simp only [hk, if_true]
    exact polyLe_cntFn h hρ
  · simp only [hk, if_false]
    exact (PolyLe.const 0).mono (Nat.zero_le _)

/-- **The closed formula of a union is a polynomial on each progression.** -/
theorem polyLe_unionFn {u : UnionData} {es is : List CntEntry} {T : ℕ} (h : qpAll u.d T es is = true)
    {ρ : ℕ} (hρ : 0 < ρ) : PolyLe 2 (fun t => unionFn u es is (T * t + ρ)) := by
  unfold qpAll at h
  rw [Bool.and_eq_true, List.all_eq_true, List.all_eq_true] at h
  unfold unionFn
  refine PolyLe.add ?_ ?_
  · exact PolyLe.list_sum (u.coef.zip es) (F := fun (ce : ℤ × CntEntry) t => ce.1 * entVal u.d ce.2 (T * t + ρ))
      (fun ce hce => PolyLe.cmul ce.1 (polyLe_entVal (h.1 ce.2 (List.of_mem_zip hce).2) hρ))
  · exact PolyLe.list_sum is (F := fun (e : CntEntry) t => isoVal u.d e (T * t + ρ))
      (fun e he => polyLe_isoVal (h.2 e he) hρ)

end PolygonLines.FL
