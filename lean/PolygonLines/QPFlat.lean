import PolygonLines.QP
import PolygonLines.FlatCnt

/-!
# The number of points of a flat on an arithmetic progression

If the denominators of the counting data divide the slopes (`qpOK T F`, checked by the kernel), then
for every `ρ > 0` the number of points `cntFn d F (T t + ρ)` is a polynomial in `t` of degree at most
`2` (`polyLe_cntFn`).
-/

namespace PolygonLines.FL

open PolygonLines.QP

lemma floor_lin {a b c : ℤ} (hc : c ≠ 0) (h : c ∣ a) (t : ℕ) : (a * t + b) / c = a / c * t + b / c := by
  obtain ⟨a', rfl⟩ := h
  rw [show c * a' * t + b = b + c * (a' * t) by ring, Int.add_mul_ediv_left _ _ hc,
    Int.mul_ediv_cancel_left _ hc]
  ring

lemma fsum_poly (a La Lb : ℤ) {c : ℕ} (hc : 0 < c) (h : (c : ℤ) ∣ La) (m : ℕ) :
    PolyLe 1 (fun t => fsum a (La * t + Lb) c m) := by
  unfold fsum
  apply PolyLe.sum
  intro i _
  have hc' : (c : ℤ) ≠ 0 := by exact_mod_cast hc.ne'
  exact (PolyLe.lin (La / c) ((a * i + Lb) / c)).congr (fun t => by
    rw [show a * (i : ℤ) + (La * t + Lb) = La * t + (a * i + Lb) by ring, floor_lin hc' h])

/-- `fastF` with a linear `Λ` and a linear length. -/
lemma fastF_poly (a La Lb Na Nb : ℤ) {c : ℕ} (hc : 0 < c) (hL : (c : ℤ) ∣ La) (hN : (c : ℤ) ∣ Na)
    (h0 : ∀ t : ℕ, 0 ≤ Na * t + Nb) :
    PolyLe 2 (fun t => fastF a (La * t + Lb) c (Na * t + Nb).toNat) := by
  have hc' : (c : ℤ) ≠ 0 := by exact_mod_cast hc.ne'
  have hcz : (0 : ℤ) < c := by exact_mod_cast hc
  -- the quotient and the remainder
  have hq : ∀ t : ℕ, (((Na * t + Nb).toNat / c : ℕ) : ℤ) = Na / c * t + Nb / c := by
    intro t
    rw [Int.natCast_div, Int.toNat_of_nonneg (h0 t), floor_lin hc' hN]
  have hr : ∀ t : ℕ, (Na * t + Nb).toNat % c = (Nb % c).toNat := by
    intro t
    have e : (((Na * t + Nb).toNat % c : ℕ) : ℤ) = Nb % c := by
      rw [Int.natCast_mod, Int.toNat_of_nonneg (h0 t)]
      obtain ⟨k, hk⟩ := hN
      rw [hk, show (c : ℤ) * k * t + Nb = Nb + c * (k * t) by ring, Int.add_mul_emod_self_left]
    have : 0 ≤ Nb % c := Int.emod_nonneg _ hc'
    omega
  have hm0 : ∀ t : ℕ, 0 ≤ Na / c * t + Nb / c := fun t => by
    rw [← hq]; exact Int.natCast_nonneg _
  have hch := PolyLe.choose_two hm0
  have hF1 := fsum_poly a La Lb hc hL c
  have hF2 := fsum_poly a La Lb hc hL (Nb % c).toNat
  have hm := PolyLe.lin (Na / c) (Nb / c)
  have := (((PolyLe.cmul (a * c) hch).add ((hm.mul hF1).mono (by norm_num))).add
    ((PolyLe.cmul (a * (Nb % c).toNat) hm).mono (by norm_num))).add (hF2.mono (by norm_num))
  refine this.congr (fun t => ?_)
  unfold fastF
  rw [hr t, hq t]
  have e2 : (Na * t + Nb).toNat / c = (Na / c * t + Nb / c).toNat := by
    rw [← hq t, Int.toNat_natCast]
  rw [e2]
  push_cast
  ring

/-- `pieceFast` with linear `q`, `A`, `B`. -/
lemma pieceFast_poly (L U : Cons) (hL : 0 < L.e2) (hU : U.e2 < 0) (qa qb Aa Ab Ba Bb : ℤ)
    (hLN : L.e2 ∣ Ba - Aa) (hUN : -U.e2 ∣ Ba - Aa) (hLL : L.e2 ∣ -L.e1 * Aa - qa * L.γ)
    (hUL : -U.e2 ∣ -U.e1 * Aa - qa * U.γ) (h0 : ∀ t : ℕ, 0 ≤ (Ba - Aa) * t + (Bb - Ab)) :
    PolyLe 2 (fun t => pieceFast L U (qa * t + qb) (Aa * t + Ab) (Ba * t + Bb)) := by
  have cU : (((-U.e2).toNat : ℕ) : ℤ) = -U.e2 := Int.toNat_of_nonneg (by omega)
  have cL : ((L.e2.toNat : ℕ) : ℤ) = L.e2 := Int.toNat_of_nonneg (by omega)
  have p1 := fastF_poly (-U.e1) (-U.e1 * Aa - qa * U.γ) (-U.e1 * (Ab + 1) - qb * U.γ) (Ba - Aa) (Bb - Ab)
    (c := (-U.e2).toNat) (by omega) (by rw [cU]; exact hUL) (by rw [cU]; exact hUN) h0
  have p2 := fastF_poly (-L.e1) (-L.e1 * Aa - qa * L.γ) (-L.e1 * (Ab + 1) - qb * L.γ) (Ba - Aa) (Bb - Ab)
    (c := L.e2.toNat) (by omega) (by rw [cL]; exact hLL) (by rw [cL]; exact hLN) h0
  have p3 := (PolyLe.lin (Ba - Aa) (Bb - Ab)).mono (show 1 ≤ 2 by norm_num)
  refine ((p1.neg.sub p2).sub p3).congr (fun t => ?_)
  unfold pieceFast
  have e1 : Ba * (t : ℤ) + Bb - (Aa * t + Ab) = (Ba - Aa) * t + (Bb - Ab) := by ring
  have e3 : -U.e1 * (Aa * (t : ℤ) + Ab + 1) - (qa * t + qb) * U.γ =
      (-U.e1 * Aa - qa * U.γ) * t + (-U.e1 * (Ab + 1) - qb * U.γ) := by ring
  have e4 : -L.e1 * (Aa * (t : ℤ) + Ab + 1) - (qa * t + qb) * L.γ =
      (-L.e1 * Aa - qa * L.γ) * t + (-L.e1 * (Ab + 1) - qb * L.γ) := by ring
  rw [e1, e3, e4, Int.toNat_of_nonneg (h0 t)]

/-- The bounds of a piece are in order for `q ≥ 1`. -/
lemma piece_le {P : Piece} (h1 : 0 < P.zld) (h2 : 0 < P.zhd) (h3 : P.zln * P.zhd < P.zhn * P.zld)
    {q : ℤ} (hq : 1 ≤ q) : (q * P.zln) / P.zld ≤ pieceHi P q := by
  unfold pieceHi
  have hA := Int.ediv_mul_le (q * P.zln) h1.ne'
  have hA' : (q * P.zln) / P.zld * P.zld * P.zhd ≤ q * P.zln * P.zhd :=
    mul_le_mul_of_nonneg_right hA h2.le
  have hlt : q * P.zln * P.zhd < q * P.zhn * P.zld := by nlinarith
  split_ifs
  · -- ⌊q zl⌋ < ⌈q zh⌉
    have : (q * P.zln) / P.zld * P.zhd < q * P.zhn := by
      by_contra hc; push Not at hc
      have := mul_le_mul_of_nonneg_right hc h1.le
      nlinarith
    have hB : -(-(q * P.zhn) / P.zhd) * P.zhd ≥ q * P.zhn := by
      have := Int.ediv_mul_le (-(q * P.zhn)) h2.ne'
      nlinarith
    have : (q * P.zln) / P.zld < -(-(q * P.zhn) / P.zhd) := by
      by_contra hc; push Not at hc
      have := mul_le_mul_of_nonneg_right hc h2.le
      nlinarith
    omega
  · apply Int.le_ediv_of_mul_le h2
    have := mul_le_mul_of_nonneg_right hA h2.le
    by_contra hc; push Not at hc
    have := mul_le_mul_of_nonneg_right hc.le h1.le
    nlinarith

/-- The slopes of the bounds of a piece (`s = T / rd`). -/
def pieceOK (cs : List Cons) (s : ℤ) (P : Piece) : Bool :=
  let L := cs.getD P.iL Cons.zero
  let U := cs.getD P.iU Cons.zero
  let Aa := s * P.zln / P.zld
  let Ba := s * P.zhn / P.zhd
  decide (0 < P.zld) && decide (0 < P.zhd) && decide (P.zln * P.zhd < P.zhn * P.zld) &&
  decide (P.zld ∣ s * P.zln) && decide (P.zhd ∣ s * P.zhn) && decide (0 < L.e2) && decide (U.e2 < 0) &&
  decide (L.e2 ∣ Ba - Aa) && decide (-U.e2 ∣ Ba - Aa) && decide (L.e2 ∣ -L.e1 * Aa - s * L.γ) &&
  decide (-U.e2 ∣ -U.e1 * Aa - s * U.γ)

/-- The check that the number of points is a polynomial on the progressions of step `T`. -/
def qpOK (d T : ℕ) (F : FlatCnt) : Bool :=
  if F.kind = 0 then decide (0 < F.rd) && decide (F.rd ∣ T)
  else if F.kind = 1 then
    decide (0 < F.rd) && decide (F.rd ∣ T) && decide (0 < F.Ad) && decide (0 < F.Bd) &&
    decide (F.Ad ∣ (T / F.rd : ℕ) * F.An) && decide (F.Bd ∣ (T / F.rd : ℕ) * F.Bn) &&
    decide (F.An * F.Bd < F.Bn * F.Ad)
  else if F.kind = 2 then
    decide (0 < F.rd) && decide (F.rd ∣ T) &&
    (List.range F.poly.lu.length).all (fun j =>
      pieceOK (consOf d F.rn F.rd (F.dirs.getD 0 []) (F.dirs.getD 1 [])) (T / F.rd : ℕ) (F.poly.piece j))
  else true

lemma n_emod {T rd ρ : ℕ} (h : rd ∣ T) (t : ℕ) : ((T * t + ρ : ℕ) : ℤ) % rd = (ρ : ℤ) % rd := by
  obtain ⟨k, rfl⟩ := h
  push_cast
  rw [show (rd : ℤ) * k * t + ρ = ρ + rd * (k * t) by ring, Int.add_mul_emod_self_left]

lemma n_ediv {T rd ρ : ℕ} (hrd : 0 < rd) (h : rd ∣ T) (t : ℕ) :
    ((T * t + ρ : ℕ) : ℤ) / rd = ((T / rd : ℕ) : ℤ) * t + (ρ : ℤ) / rd := by
  obtain ⟨k, rfl⟩ := h
  have hrd' : (rd : ℤ) ≠ 0 := by exact_mod_cast hrd.ne'
  rw [Nat.mul_div_cancel_left _ hrd]
  push_cast
  rw [show (rd : ℤ) * k * t + ρ = ρ + rd * (k * t) by ring, Int.add_mul_ediv_left _ _ hrd']
  ring

/-- **The number of points of a flat on a progression is a polynomial of degree at most `2`.** -/
theorem polyLe_cntFn {d T : ℕ} {F : FlatCnt} (h : qpOK d T F = true) {ρ : ℕ} (hρ : 0 < ρ) :
    PolyLe 2 (fun t => cntFn d F (T * t + ρ)) := by
  unfold qpOK at h
  by_cases h0 : F.kind = 0
  · rw [if_pos h0] at h
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    refine ((PolyLe.const (if (ρ : ℤ) % F.rd = 0 then 1 else 0)).mono (Nat.zero_le _)).congr (fun t => ?_)
    unfold cntFn; rw [if_pos h0, n_emod h.2]
  rw [if_neg h0] at h
  by_cases h1 : F.kind = 1
  · rw [if_pos h1] at h
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨⟨⟨⟨⟨hrd, hT⟩, hAd⟩, hBd⟩, hAdv⟩, hBdv⟩, hAB⟩ := h
    by_cases hr : (ρ : ℤ) % F.rd = 0
    · set s : ℤ := ((T / F.rd : ℕ) : ℤ)
      set q0 : ℤ := (ρ : ℤ) / F.rd
      have hq0 : 1 ≤ q0 := by
        have : (F.rd : ℤ) ∣ ρ := Int.dvd_of_emod_eq_zero hr
        obtain ⟨k, hk⟩ := this
        have : (0 : ℤ) < ρ := by exact_mod_cast hρ
        have hrd' : (0 : ℤ) < F.rd := by exact_mod_cast hrd
        simp only [q0, hk, Int.mul_ediv_cancel_left _ hrd'.ne']
        nlinarith
      have hs : 0 ≤ s := Int.natCast_nonneg _
      -- the two ends
      have eB : ∀ t : ℕ, -(-((s * t + q0) * F.Bn) / F.Bd) =
          (s * F.Bn / F.Bd) * t + -(-(q0 * F.Bn) / F.Bd) := by
        intro t
        rw [show -((s * t + q0) * F.Bn) = (-(s * F.Bn)) * t + -(q0 * F.Bn) by ring,
          floor_lin hBd.ne' (dvd_neg.mpr hBdv)]
        rw [Int.neg_ediv_of_dvd hBdv]; ring
      have eA : ∀ t : ℕ, (s * t + q0) * F.An / F.Ad = (s * F.An / F.Ad) * t + q0 * F.An / F.Ad := by
        intro t
        rw [show (s * t + q0) * F.An = (s * F.An) * t + q0 * F.An by ring, floor_lin hAd.ne' hAdv]
      have hpos : ∀ t : ℕ, 0 ≤ -(-((s * t + q0) * F.Bn) / F.Bd) - (s * t + q0) * F.An / F.Ad - 1 := by
        intro t
        have hq : 1 ≤ s * t + q0 := by nlinarith [Int.natCast_nonneg t]
        set q := s * t + q0
        have h1 := Int.ediv_mul_le (q * F.An) hAd.ne'
        have h2 := Int.ediv_mul_le (-(q * F.Bn)) hBd.ne'
        have h3 : q * F.An * F.Bd < q * F.Bn * F.Ad := by nlinarith
        have : (q * F.An) / F.Ad < -(-(q * F.Bn) / F.Bd) := by
          by_contra hc; push Not at hc
          have := mul_le_mul_of_nonneg_right hc hBd.le
          have := mul_le_mul_of_nonneg_right h1 hBd.le
          nlinarith
        omega
      refine (((PolyLe.lin (s * F.Bn / F.Bd - s * F.An / F.Ad)
        (-(-(q0 * F.Bn) / F.Bd) - q0 * F.An / F.Ad - 1)).mono (by norm_num))).congr (fun t => ?_)
      unfold cntFn; rw [if_neg h0, if_pos h1, n_emod hT, if_pos hr, n_ediv hrd hT,
        max_eq_right (hpos t), eB, eA]
      ring
    · refine ((PolyLe.const 0).mono (Nat.zero_le _)).congr (fun t => ?_)
      unfold cntFn; rw [if_neg h0, if_pos h1, n_emod hT, if_neg hr]
  rw [if_neg h1] at h
  by_cases h2 : F.kind = 2
  · rw [if_pos h2] at h
    simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range] at h
    obtain ⟨⟨hrd, hT⟩, hp⟩ := h
    by_cases hr : (ρ : ℤ) % F.rd = 0
    · set s : ℤ := ((T / F.rd : ℕ) : ℤ)
      set q0 : ℤ := (ρ : ℤ) / F.rd
      have hq0 : 1 ≤ q0 := by
        have : (F.rd : ℤ) ∣ ρ := Int.dvd_of_emod_eq_zero hr
        obtain ⟨k, hk⟩ := this
        have : (0 : ℤ) < ρ := by exact_mod_cast hρ
        have hrd' : (0 : ℤ) < F.rd := by exact_mod_cast hrd
        simp only [q0, hk, Int.mul_ediv_cancel_left _ hrd'.ne']
        nlinarith
      have hs : 0 ≤ s := Int.natCast_nonneg _
      set cs := consOf d F.rn F.rd (F.dirs.getD 0 []) (F.dirs.getD 1 [])
      have hpiece : ∀ j < F.poly.lu.length, PolyLe 2 (fun t =>
          let q := s * t + q0
          let P := F.poly.piece j
          pieceFast (cs.getD P.iL Cons.zero) (cs.getD P.iU Cons.zero) q ((q * P.zln) / P.zld) (pieceHi P q)) := by
        intro j hj
        have hpj := hp j hj
        set P := F.poly.piece j
        unfold pieceOK at hpj
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hpj
        obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hzl, hzh⟩, hzz⟩, hdl⟩, hdh⟩, hL⟩, hU⟩, hLN⟩, hUN⟩, hLL⟩, hUL⟩ := hpj
        set L := cs.getD P.iL Cons.zero
        set U := cs.getD P.iU Cons.zero
        set Aa := s * P.zln / P.zld
        set Ba := s * P.zhn / P.zhd
        set Ab := q0 * P.zln / P.zld
        set Bb := pieceHi P q0
        have eA : ∀ t : ℕ, (s * t + q0) * P.zln / P.zld = Aa * t + Ab := by
          intro t
          rw [show (s * t + q0) * P.zln = (s * P.zln) * t + q0 * P.zln by ring, floor_lin hzl.ne' hdl]
        have eB : ∀ t : ℕ, pieceHi P (s * t + q0) = Ba * t + Bb := by
          intro t
          simp only [Bb, pieceHi]
          split_ifs
          · rw [show -((s * t + q0) * P.zhn) = (-(s * P.zhn)) * t + -(q0 * P.zhn) by ring,
              floor_lin hzh.ne' (dvd_neg.mpr hdh), Int.neg_ediv_of_dvd hdh]
            ring
          · rw [show (s * t + q0) * P.zhn = (s * P.zhn) * t + q0 * P.zhn by ring, floor_lin hzh.ne' hdh]
        have hnn : ∀ t : ℕ, 0 ≤ (Ba - Aa) * t + (Bb - Ab) := by
          intro t
          have hq : 1 ≤ s * t + q0 := by nlinarith [Int.natCast_nonneg t]
          have := piece_le hzl hzh hzz hq
          rw [eA, eB] at this
          linarith
        refine (pieceFast_poly L U hL hU s q0 Aa Ab Ba Bb hLN hUN hLL hUL hnn).congr (fun t => ?_)
        simp only
        rw [eA, eB]
      have := PolyLe.list_sum (List.range F.poly.lu.length) (fun j hj => hpiece j (List.mem_range.mp hj))
      refine this.congr (fun t => ?_)
      unfold cntFn; rw [if_neg h0, if_neg h1, if_pos h2, n_emod hT, if_pos hr]
      simp only [n_ediv hrd hT]
      rfl
    · refine ((PolyLe.const 0).mono (Nat.zero_le _)).congr (fun t => ?_)
      unfold cntFn; rw [if_neg h0, if_neg h1, if_pos h2, n_emod hT, if_neg hr]
  · refine ((PolyLe.const 0).mono (Nat.zero_le _)).congr (fun t => ?_)
    unfold cntFn; rw [if_neg h0, if_neg h1, if_neg h2]

end PolygonLines.FL
