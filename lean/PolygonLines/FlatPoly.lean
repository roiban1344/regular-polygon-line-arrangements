import PolygonLines.FlatCount
import PolygonLines.Slices

/-!
# The number of points of a polygon

For a parametrized flat of dimension 2, the simplex rows become constraints on the parameters
`(x, y)` (`consOf`), and the number of points is the sum over the slices (`E_poly`).
-/

namespace PolygonLines.FL

open Finset

/-- The constraints on the parameters of a flat of dimension 2. -/
def consOf (d : ℕ) (rn : List ℤ) (rd : ℕ) (w1 w2 : List ℤ) : List Cons :=
  (simplexRows d).map (fun s => ⟨eco d w1 s, eco d w2 s, gam d rn rd s⟩)

section poly

variable {d : ℕ} {R : List (List ℤ)} {rn : List ℤ} {rd : ℕ} {L : ℤ}
  {M : List (List ℤ)} {bez : List ℤ} {bez0 : ℤ}

lemma dot_combo_two {x y : ℤ} {w1 w2 t : List ℤ} (hw1 : w1.length = d) (hw2 : w2.length = d)
    (ht : t.length = d) : dot (combo d [x, y] [w1, w2]) t = x * dot w1 t + y * dot w2 t := by
  rw [dot_combo d t ht [w1, w2] (by intro r hr; simp at hr; rcases hr with rfl | rfl <;> assumption) [x, y]]
  simp

/-- **A polygon.** -/
theorem E_poly {w1 w2 a1 a2 : List ℤ} (H : ParamOK d R rn rd [w1, w2] [a1, a2] L M bez bez0)
    (hd0 : 0 < d) {D : PolyData} (hD : checkPoly (consOf d rn rd w1 w2) D = true) {n : ℕ} (hn : 0 < n) :
    (E d R n : ℤ) = if (rd : ℤ) ∣ n then
      ∑ j ∈ range D.lu.length, ∑ x ∈ xrange (D.piece j) ((n : ℤ) / rd),
        sliceCount ((consOf d rn rd w1 w2).getD (D.piece j).iL Cons.zero)
          ((consOf d rn rd w1 w2).getD (D.piece j).iU Cons.zero) ((n : ℤ) / rd) x
      else 0 := by
  set q := (n : ℤ) / rd with hq
  set cs := consOf d rn rd w1 w2 with hcs
  have hw1 : w1.length = d := H.dirl w1 (by simp)
  have hw2 : w2.length = d := H.dirl w2 (by simp)
  have hT := card_eq_of H ((polyPoints cs D q).image (fun xy => [xy.1, xy.2])) (n := n) (fun hd κ => ?_)
  · rw [hT]
    split_ifs with hd
    · have hrd : (0 : ℤ) < rd := by exact_mod_cast Nat.pos_of_ne_zero H.rd0
      have hq0 : 0 < q := by
        obtain ⟨c, hc⟩ := hd
        have : (0 : ℤ) < n := by exact_mod_cast hn
        rw [hq, hc, Int.mul_ediv_cancel_left _ hrd.ne']
        rw [hc] at this; exact pos_of_mul_pos_right this hrd.le
      rw [Finset.card_image_of_injective _ (fun a b hab => by
        simp only [List.cons.injEq, and_true] at hab; exact Prod.ext hab.1 hab.2)]
      exact card_polyPoints hD hq0
    · simp
  · have hrd : (0 : ℤ) < rd := by exact_mod_cast Nat.pos_of_ne_zero H.rd0
    have hq0 : 0 < q := by
      obtain ⟨c, hc⟩ := hd
      have : (0 : ℤ) < n := by exact_mod_cast hn
      rw [hq, hc, Int.mul_ediv_cancel_left _ hrd.ne']
      rw [hc] at this; exact pos_of_mul_pos_right this hrd.le
    have key : ∀ x y : ℤ, vecOf d (plist d rn rd n [w1, w2] [x, y]) ∈ S3.Lam d n ↔
        ∀ c ∈ cs, c.holds q x y := by
      intro x y
      have hres : ∀ s ∈ simplexRows d, dot s (pn (vecOf d (plist d rn rd n [w1, w2] [x, y])) n) =
          eco d w1 s * x + eco d w2 s * y + q * gam d rn rd s := by
        intro s hs
        rw [resid_plist H hd [x, y] (wf_simplexRows d s hs),
          dot_combo_two hw1 hw2 (by simp [wf_simplexRows d s hs]), ← hq, eco, eco, dot_comm w1, dot_comm w2]
        ring
      constructor
      · intro hl c hc
        rw [hcs, consOf, List.mem_map] at hc
        obtain ⟨s, hs, rfl⟩ := hc
        have := lam_simplex hd0 hl s hs
        rw [hres s hs] at this
        unfold Cons.holds
        exact this
      · intro hall
        apply simplex_lam hd0
        intro s hs
        rw [hres s hs]
        have := hall _ (by rw [hcs, consOf]; exact List.mem_map_of_mem hs)
        unfold Cons.holds at this
        exact this
    simp only [Finset.mem_image]
    constructor
    · rintro ⟨⟨x, y⟩, hxy, rfl⟩
      exact ⟨rfl, (key x y).mpr ((mem_polyPoints hD hq0).mp hxy)⟩
    · rintro ⟨hl, hlam⟩
      obtain ⟨x, y, rfl⟩ : ∃ x y, κ = [x, y] := by
        match κ, hl with
        | [x, y], _ => exact ⟨x, y, rfl⟩
      exact ⟨(x, y), (mem_polyPoints hD hq0).mpr ((key x y).mp hlam), rfl⟩

end poly

end PolygonLines.FL
