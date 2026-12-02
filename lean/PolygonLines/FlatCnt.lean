import PolygonLines.PolyFast
import PolygonLines.Union

/-!
# The number of points of a flat as a function of the scale

A flat with its counting data (`FlatCnt`: a parametrization and the data of a point, a segment, a
polygon, or a certificate of emptiness) has `E d R n = cntFn F n` for `n > 0` (`E_eq_cntFn`). The kernel
evaluates `cntFn` quickly.
-/

namespace PolygonLines.FL

open Finset

/-- A flat with the data for counting its points. -/
structure FlatCnt where
  kind : ℕ
  R : List (List ℤ)
  rn : List ℤ
  rd : ℕ
  dirs : List (List ℤ)
  duals : List (List ℤ)
  L : ℤ
  M : List (List ℤ)
  bez : List ℤ
  bez0 : ℤ
  An : ℤ
  Ad : ℤ
  Bn : ℤ
  Bd : ℤ
  poly : PolyData
  ekind : ℕ
  μ : List ℤ
  ν : List ℤ

/-- The upper end of the range of `x` of a piece. -/
def pieceHi (P : Piece) (q : ℤ) : ℤ :=
  if P.last then -((-(q * P.zhn)) / P.zhd) - 1 else (q * P.zhn) / P.zhd

/-- The number of points at the scale `n`. -/
def cntFn (d : ℕ) (F : FlatCnt) (n : ℕ) : ℤ :=
  if F.kind = 0 then (if (n : ℤ) % F.rd = 0 then 1 else 0)
  else if F.kind = 1 then
    (if (n : ℤ) % F.rd = 0 then
      max 0 ((-((-((n : ℤ) / F.rd * F.Bn)) / F.Bd)) - ((n : ℤ) / F.rd * F.An) / F.Ad - 1) else 0)
  else if F.kind = 2 then
    (if (n : ℤ) % F.rd = 0 then
      let q := (n : ℤ) / F.rd
      let cs := consOf d F.rn F.rd (F.dirs.getD 0 []) (F.dirs.getD 1 [])
      ((List.range F.poly.lu.length).map (fun j =>
        let P := F.poly.piece j
        pieceFast (cs.getD P.iL Cons.zero) (cs.getD P.iU Cons.zero) q ((q * P.zln) / P.zld) (pieceHi P q))).sum
    else 0)
  else 0

/-- The checks of the counting data. -/
def checkFlatCnt (d : ℕ) (F : FlatCnt) : Bool :=
  if F.kind = 3 then
    F.R.all (fun r => r.length == d + 1) &&
    (if F.ekind = 1 then checkIncons (d + 1) F.R F.μ else checkFarkas d F.R F.μ F.ν)
  else
    checkParam d F.R F.rn F.rd F.dirs F.duals F.L F.M F.bez F.bez0 &&
    (if F.kind = 0 then F.dirs.length == 0 && (simplexRows d).all (fun s => decide (0 < gam d F.rn F.rd s))
     else if F.kind = 1 then F.dirs.length == 1 && checkSeg d F.rn F.rd (F.dirs.getD 0 []) F.An F.Ad F.Bn F.Bd
     else F.kind == 2 && F.dirs.length == 2 &&
       checkPoly (consOf d F.rn F.rd (F.dirs.getD 0 []) (F.dirs.getD 1 [])) F.poly)

lemma list_sum_range (m : ℕ) (f : ℕ → ℤ) : ((List.range m).map f).sum = ∑ j ∈ Finset.range m, f j := by
  induction m with
  | zero => simp
  | succ m ih => rw [List.range_succ, List.map_append, List.sum_append, ih, Finset.sum_range_succ]; simp

lemma dvd_iff_emod {a : ℤ} {b : ℕ} : (b : ℤ) ∣ a ↔ a % b = 0 := Int.dvd_iff_emod_eq_zero

lemma xrange_eq (P : Piece) (q : ℤ) : xrange P q = Finset.Ioc ((q * P.zln) / P.zld) (pieceHi P q) := by
  unfold xrange pieceHi
  split_ifs
  · ext x; simp only [Finset.mem_Ioo, Finset.mem_Ioc]; omega
  · rfl

/-- **The number of points of a flat.** -/
theorem E_eq_cntFn {d : ℕ} (hd0 : 0 < d) {F : FlatCnt} (h : checkFlatCnt d F = true) {n : ℕ} (hn : 0 < n) :
    (E d F.R n : ℤ) = cntFn d F n := by
  classical
  unfold checkFlatCnt at h
  by_cases h3 : F.kind = 3
  · rw [if_pos h3] at h
    simp only [Bool.and_eq_true, List.all_eq_true, beq_iff_eq] at h
    obtain ⟨hwf, hc⟩ := h
    have hcnt : cntFn d F n = 0 := by unfold cntFn; simp [h3]
    rw [hcnt]
    unfold E
    rw [Nat.cast_eq_zero, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro p hp hon
    split_ifs at hc
    · exact incons_sound hwf hc hn hon
    · exact farkas_sound' hd0 hwf hc hp hon
  rw [if_neg h3] at h
  simp only [Bool.and_eq_true] at h
  obtain ⟨hpar, hk⟩ := h
  have H := paramOK_of_check hpar
  by_cases h0 : F.kind = 0
  · rw [if_pos h0] at hk
    simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true, decide_eq_true_eq] at hk
    obtain ⟨hl, hγ⟩ := hk
    have hdirs : F.dirs = [] := List.length_eq_zero_iff.mp hl
    have hduals : F.duals = [] := List.length_eq_zero_iff.mp (by rw [← H.dl, hl])
    rw [hdirs, hduals] at H
    rw [E_point H hd0 hγ hn]
    unfold cntFn; rw [if_pos h0]
    simp only [dvd_iff_emod]; split_ifs <;> simp
  by_cases h1 : F.kind = 1
  · rw [if_neg h0, if_pos h1] at hk
    simp only [Bool.and_eq_true, beq_iff_eq] at hk
    obtain ⟨hl, hs⟩ := hk
    obtain ⟨w, hw⟩ : ∃ w, F.dirs = [w] := List.length_eq_one_iff.mp hl
    obtain ⟨a, ha⟩ : ∃ a, F.duals = [a] := List.length_eq_one_iff.mp (by rw [← H.dl, hl])
    rw [hw, ha] at H
    rw [hw] at hs
    rw [E_seg H hd0 hs hn]
    unfold cntFn; rw [if_neg h0, if_pos h1]
    simp only [dvd_iff_emod, List.getD_cons_zero] at *
    split_ifs
    · rw [Int.toNat_eq_max, max_comm]
    · rfl
  · rw [if_neg h0, if_neg h1] at hk
    simp only [Bool.and_eq_true, beq_iff_eq] at hk
    obtain ⟨⟨hk2, hl⟩, hp⟩ := hk
    obtain ⟨w1, w2, hw⟩ : ∃ w1 w2, F.dirs = [w1, w2] := List.length_eq_two.mp hl
    obtain ⟨a1, a2, ha⟩ : ∃ a1 a2, F.duals = [a1, a2] := List.length_eq_two.mp (by rw [← H.dl, hl])
    rw [hw, ha] at H
    rw [hw] at hp
    simp only [List.getD_cons_zero, List.getD_cons_succ] at hp
    rw [E_poly H hd0 hp hn]
    unfold cntFn; rw [if_neg h0, if_neg h1, if_pos hk2]
    simp only [dvd_iff_emod, hw, List.getD_cons_zero, List.getD_cons_succ]
    split_ifs with hdvd
    · rw [list_sum_range]
      apply Finset.sum_congr rfl
      intro j hj
      obtain ⟨-, -, hpc, -⟩ := checkPoly_spec hp
      have hpj := hpc j (Finset.mem_range.mp hj)
      simp only [checkPiece, Bool.and_eq_true, decide_eq_true_eq] at hpj
      rw [xrange_eq, sum_slices_fast _ _ hpj.1.1.1.1.1.1.2 hpj.1.1.1.1.1.2]
    · rfl

end PolygonLines.FL

namespace PolygonLines.FL

instance : Inhabited Cons := ⟨Cons.zero⟩
instance : Inhabited EndCert := ⟨⟨0, 0, 0⟩⟩
instance : Inhabited PolyData := ⟨⟨[], [], default, default⟩⟩
instance : Inhabited FlatCnt := ⟨⟨3, [], [], 1, [], [], 1, [], [], 0, 0, 1, 0, 1, default, 1, [], []⟩⟩

/-- The counting data of an element of the closure (`kind = 0`: coefficient `0`; `1`: inside `H`,
with the certificate that `H` contains it; `2`: the flat and its intersection with `H`, with the
certificates that `WH` is the flat `W ∪ [H]`). -/
structure CntEntry where
  kind : ℕ
  Hcert : List (ℤ × List ℤ)
  W : FlatCnt
  WH : FlatCnt
  certA : List (ℤ × List ℤ)
  certB : List (ℤ × List ℤ)

end PolygonLines.FL
