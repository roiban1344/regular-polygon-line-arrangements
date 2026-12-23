import ElementaryBoundaryCancellation
import Mathlib.Data.Rat.Lemmas

/-!
# Symbolic counting of the projected anchor strata

All interval strata have lattice divisor six. The bounds below have
already been multiplied by six, so k is the dilation n/6. A finite
certificate checks cancellation of the inward endpoint phases as a
multiset. Only lengths and endpoint denominators remain.
-/

namespace ElementaryAnchorIntervals

open ElementaryBoundaryCancellation

structure Interval where
  lo : ℚ
  hi : ℚ
  weight : ℕ
  deriving DecidableEq, Repr

def indicator (k d : ℕ) : ℚ := if d ∣ k then 1 else 0

@[simp] theorem indicator_one (k : ℕ) : indicator k 1 = 1 := by simp [indicator]

theorem hit_mul_nat (k : ℕ) (x : ℚ) :
    integerHit ((k : ℚ)*x) = indicator k x.den := by
  have hd : (x.den : ℤ) ≠ 0 := by exact_mod_cast x.den_ne_zero
  have h : ((k : ℚ)*x).den = 1 ↔ x.den ∣ k := by
    have hq : (k : ℚ)*x = (((k : ℤ)*x.num : ℤ) : ℚ)/(x.den : ℤ) := by
      push_cast
      rw [mul_div_assoc,x.num_div_den]
    rw [hq,Rat.den_div_intCast_eq_one_iff _ _ hd, ← Int.natAbs_dvd_natAbs]
    simp only [Int.natAbs_mul,Int.natAbs_natCast]
    exact x.reduced.symm.dvd_mul_right
  by_cases hk : x.den ∣ k
  · rw [indicator, ite_eq_left hk]
    exact integerHit_integral _ ⟨_,Rat.coe_int_num_of_den_eq_one (h.mpr hk)⟩
  · rw [indicator, ite_eq_right hk]
    apply integerHit_nonintegral
    rintro ⟨z,hz⟩
    exact hk (h.mp (by rw [← hz]; simp))

theorem saw_fract_mul (k : ℕ) (x : ℚ) :
    saw ((k : ℚ)*Int.fract x) = saw ((k : ℚ)*x) := by
  have he : (k : ℚ)*Int.fract x = (k : ℚ)*x + ((-(k : ℤ)*⌊x⌋ : ℤ) : ℚ) := by
    unfold Int.fract
    push_cast
    ring
  rw [he,saw_add_int]

def endpoints (rows : List Interval) : List ℚ :=
  rows.flatMap (fun r => List.replicate r.weight r.lo ++ List.replicate r.weight (-r.hi))

def phases (rows : List Interval) : List ℚ := (endpoints rows).map Int.fract

def endDenoms (rows : List Interval) : List ℕ := (endpoints rows).map Rat.den

def length (rows : List Interval) : ℚ :=
  (rows.map fun r => (r.weight : ℚ)*(r.hi-r.lo)).sum

def intervalSum (rows : List Interval) (k : ℕ) : ℚ :=
  (rows.map fun r => (r.weight : ℚ)*
      ((⌈(k : ℚ)*r.hi⌉ : ℚ)-(⌊(k : ℚ)*r.lo⌋ : ℚ)-1)).sum

def denomSum (l : List ℕ) (k : ℕ) : ℚ := (l.map (indicator k)).sum

theorem interval_decomp (rows : List Interval) (k : ℕ) :
    intervalSum rows k = (k : ℚ)*length rows - denomSum (endDenoms rows) k/2 +
      ((phases rows).map (fun a => saw ((k : ℚ)*a))).sum := by
  induction rows with
  | nil => simp [intervalSum,length,denomSum,endDenoms,endpoints,phases]
  | cons r rs ih =>
    have h := open_interval_decomposition ((k : ℚ)*r.lo) ((k : ℚ)*r.hi)
    rw [hit_mul_nat,hit_mul_nat] at h
    simp only [intervalSum,length,List.map_cons,List.sum_cons,denomSum,endDenoms,
      phases,endpoints,List.flatMap_cons,List.map_append,List.map_replicate,List.sum_append,
      List.sum_replicate,Rat.neg_den,List.map_map,
      saw_fract_mul, nsmul_eq_mul, mul_neg] at ih ⊢
    rw [h, saw_neg]
    linarith [ih]

theorem symmetric_phases (l : List ℚ) (k : ℕ)
    (h : l.Perm (l.map fun a => Int.fract (-a))) :
    (l.map (fun a => saw ((k : ℚ)*a))).sum = 0 := by
  have he := (h.map (fun a => saw ((k : ℚ)*a))).sum_eq
  rw [List.map_map] at he
  change (l.map (fun a => saw ((k : ℚ)*a))).sum =
    (l.map (fun a => saw ((k : ℚ)*Int.fract (-a)))).sum at he
  simp only [saw_fract_mul,mul_neg,saw_neg] at he
  have hn : (l.map (fun a => -saw ((k : ℚ)*a))).sum =
      -(l.map (fun a => saw ((k : ℚ)*a))).sum := by
    rw [List.sum_neg,List.map_map]
    rfl
  rw [hn] at he
  linarith

/-- Arithmetic certificate: after phase symmetry and two scalar
aggregations, each interval contributes its length and half-endpoints. -/
theorem interval_certificate (rows : List Interval) (k : ℕ)
    (hphase : (phases rows).Perm ((phases rows).map fun a => Int.fract (-a)))
    (lens : ℚ) (ds : List ℕ) (hlen : length rows = lens)
    (hd : (endDenoms rows).Perm ds) :
    intervalSum rows k = (k : ℚ)*lens - denomSum ds k/2 := by
  have hh := (hd.map (indicator k)).sum_eq
  rw [interval_decomp,hlen,symmetric_phases _ _ hphase]
  simp only [denomSum] at hh ⊢
  rw [hh,add_zero]

theorem perm_of_sort_eq {α : Type*} (a b : List α) (le : α → α → Bool)
    (h : a.mergeSort le = b.mergeSort le) : a.Perm b := by
  exact (List.mergeSort_perm a le).symm.trans (h ▸ List.mergeSort_perm b le)

/-- A compact interval record for kernel evaluation. In particular, the
weighted endpoints need not be expanded into a long permutation. -/
structure Reduced where
  weight : ℕ
  len : ℚ
  leftDen : ℕ
  rightDen : ℕ
  leftPhase : ℚ
  rightPhase : ℚ
  deriving DecidableEq, Repr

def reduce (r : Interval) : Reduced :=
  ⟨r.weight,r.hi-r.lo,r.lo.den,r.hi.den,Int.fract r.lo,Int.fract (-r.hi)⟩

def reducedSum (rows : List Reduced) (k : ℕ) : ℚ :=
  (rows.map fun r => (r.weight : ℚ)*((k : ℚ)*r.len -
    (indicator k r.leftDen + indicator k r.rightDen)/2 +
    saw ((k : ℚ)*r.leftPhase) + saw ((k : ℚ)*r.rightPhase))).sum

theorem intervalSum_reduced (rows : List Interval) (k : ℕ) :
    intervalSum rows k = reducedSum (rows.map reduce) k := by
  induction rows with
  | nil => rfl
  | cons r rs ih =>
    have h := open_interval_decomposition ((k : ℚ)*r.lo) ((k : ℚ)*r.hi)
    rw [hit_mul_nat,hit_mul_nat] at h
    simp only [intervalSum,reducedSum,List.map_cons,List.sum_cons,reduce,saw_fract_mul,
      mul_neg] at ih ⊢
    rw [ih,h]
    ring

theorem phase_complement (k : ℕ) (a b : ℚ) (h : a+b = 1) :
    saw ((k : ℚ)*a) = -saw ((k : ℚ)*b) := by
  have hs := opposite_phase (k : ℤ) 1 a b (by exact_mod_cast h)
  push_cast at hs
  linarith

theorem phase_half (k : ℕ) : saw ((k : ℚ)*(1/2)) = 0 := by
  have h := self_opposite_phase (k : ℤ) 1 (1/2) (by norm_num)
  exact_mod_cast h

@[simp] theorem phase_zero (k : ℕ) : saw ((k : ℚ)*0) = 0 := by simp [saw]

#print axioms hit_mul_nat
#print axioms interval_certificate
#print axioms intervalSum_reduced
#print axioms phase_complement

end ElementaryAnchorIntervals
