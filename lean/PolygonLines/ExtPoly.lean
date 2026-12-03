import PolygonLines.ExtDefs

/-!
# The identities on each residue class are polynomial

For `ρ ≥ 1` and `n = 2520 t + ρ`, both sides of an identity are polynomials in `t` of degree at most `4`
(`polyLe_ident`), so an identity holds on the class once it holds at `t = 0, …, 4` (`ident_of_class`).
-/

namespace PolygonLines.FL

open PolygonLines S3 QP

theorem U3_qp : qpAll U3u.d 2520 U3es U3is = true := by decide +kernel
theorem U4_qp : qpAll U4u.d 2520 U4es U4is = true := by decide +kernel
theorem U5_qp : qpAll U5u.d 2520 U5es U5is = true := by decide +kernel
theorem U6_qp : qpAll U6u.d 2520 U6es U6is = true := by decide +kernel
theorem U7_qp : qpAll U7u.d 2520 U7es U7is = true := by decide +kernel

lemma dZ_class {m : ℕ} (hm : m ∣ 2520) (ρ t : ℕ) : dZ m (2520 * t + ρ) = dZ m ρ := by
  unfold dZ
  obtain ⟨k, hk⟩ := hm
  rw [hk, show m * k * t + ρ = ρ + m * (k * t) by ring, Nat.add_mul_mod_self_left]

lemma mList_dvd : ∀ i < 12, mList.getD i 1 ∣ 2520 := by
  intro i hi; interval_cases i <;> decide

lemma polyLe_pow (a b : ℤ) : ∀ k, PolyLe k (fun t => (a * t + b) ^ k)
  | 0 => ((PolyLe.const 1)).congr (fun t => by simp)
  | k + 1 => ((polyLe_pow a b k).mul (PolyLe.lin a b)).congr (fun t => by ring)

/-- The right sides are polynomials of degree at most `4`. -/
theorem polyLe_tgt (cs : List ℤ) (ρ : ℕ) : PolyLe 4 (fun t => tgt cs (2520 * t + ρ)) := by
  set D : ℤ := ((List.range 12).map (fun i => cs.getD (5 + i) 0 * dZ (mList.getD i 1) ρ)).sum
  have h := ((((polyLe_pow 2520 ρ 4).cmul (cs.getD 0 0)).add (((polyLe_pow 2520 ρ 3).cmul (cs.getD 1 0)).mono
    (by norm_num))).add (((polyLe_pow 2520 ρ 2).cmul (cs.getD 2 0 + cs.getD 4 0 * dZ 6 ρ)).mono (by norm_num))).add
    (((polyLe_pow 2520 ρ 1).cmul (cs.getD 3 0 + D)).mono (by norm_num))
  refine h.congr (fun t => ?_)
  beta_reduce
  unfold tgt
  have e : ((List.range 12).map (fun i => cs.getD (5 + i) 0 * dZ (mList.getD i 1) (2520 * t + ρ))).sum = D := by
    simp only [D]
    congr 1
    apply List.map_congr_left
    intro i hi
    rw [dZ_class (mList_dvd i (List.mem_range.mp hi))]
  rw [e, dZ_class (by norm_num) ρ t]
  push_cast
  ring

/-- Each `L_j` is a polynomial of degree at most `3` on a residue class. -/
theorem polyLe_Lval {ρ : ℕ} (hρ : 1 ≤ ρ) (i : ℕ) : PolyLe 3 (fun t => (Lvals (2520 * t + ρ)).getD i 0) := by
  have hρ0 : 0 < ρ := by omega
  rcases Nat.lt_or_ge i 6 with hi | hi
  · interval_cases i
    · have hc := PolyLe.choose_three (a := 2520) (b := (ρ : ℤ) - 1) (fun t => by
        have h1 : (1 : ℤ) ≤ ρ := by exact_mod_cast hρ
        have h2 : (0 : ℤ) ≤ t := by positivity
        linarith)
      have hF := (polyLe_cntFn F2_qp hρ0).mono (show 2 ≤ 3 by norm_num)
      refine (hc.sub hF).congr (fun t => ?_)
      beta_reduce
      simp only [Lvals, List.getD_cons_zero]
      have e : (2520 * t + ρ - 1 : ℕ) = (2520 * (t : ℤ) + ((ρ : ℤ) - 1)).toNat := by
        rw [show 2520 * (t : ℤ) + ((ρ : ℤ) - 1) = ((2520 * t + ρ - 1 : ℕ) : ℤ) by
          push_cast [Nat.cast_sub (by omega : 1 ≤ 2520 * t + ρ)]; ring, Int.toNat_natCast]
      rw [e]
    · exact ((polyLe_unionFn U3_qp hρ0).mono (by norm_num)).congr (fun t => by simp [Lvals])
    · exact ((polyLe_unionFn U4_qp hρ0).mono (by norm_num)).congr (fun t => by simp [Lvals])
    · exact ((polyLe_unionFn U5_qp hρ0).mono (by norm_num)).congr (fun t => by simp [Lvals])
    · exact ((polyLe_unionFn U6_qp hρ0).mono (by norm_num)).congr (fun t => by simp [Lvals])
    · exact ((polyLe_unionFn U7_qp hρ0).mono (by norm_num)).congr (fun t => by simp [Lvals])
  · exact ((PolyLe.const 0).mono (by norm_num)).congr (fun t => by
      rw [List.getD_eq_default _ _ (show (Lvals (2520 * t + ρ)).length ≤ i by simp [Lvals]; omega)])

/-- The left sides are polynomials of degree at most `4`. -/
theorem polyLe_lhs (I : Ident) {ρ : ℕ} (hρ : 1 ≤ ρ) :
    PolyLe 4 (fun t => I.scale * ((2520 * t + ρ : ℕ) : ℤ) * comb I.as (Lvals (2520 * t + ρ))) := by
  have hs : PolyLe 3 (fun t => comb I.as (Lvals (2520 * t + ρ))) :=
    (PolyLe.list_sum (List.range 6) (F := fun i t => I.as.getD i 0 * (Lvals (2520 * t + ρ)).getD i 0)
      (fun i _ => (polyLe_Lval hρ i).cmul _)).congr (fun t => rfl)
  have h := ((PolyLe.lin 2520 ρ).cmul I.scale).mul hs
  refine h.congr (fun t => ?_)
  beta_reduce
  push_cast; ring

/-- **An identity on a residue class.** -/
theorem ident_of_class {ρ : ℕ} (hρ : 1 ≤ ρ) (hc : classOK ρ = true) {I : Ident} (hI : I ∈ idents) (t : ℕ) :
    I.scale * ((2520 * t + ρ : ℕ) : ℤ) * comb I.as (Lvals (2520 * t + ρ)) = tgt I.cs (2520 * t + ρ) := by
  have := ((polyLe_lhs I hρ).sub (polyLe_tgt I.cs ρ)).eq_zero (fun s hs => by
    unfold classOK at hc
    have h1 := List.all_eq_true.mp hc s (List.mem_range.mpr (by omega))
    simp only at h1
    have h2 := List.all_eq_true.mp h1 I hI
    unfold identAt at h2
    simp only [beq_iff_eq] at h2
    push_cast at h2 ⊢
    rw [h2]; ring) t
  linarith

end PolygonLines.FL
