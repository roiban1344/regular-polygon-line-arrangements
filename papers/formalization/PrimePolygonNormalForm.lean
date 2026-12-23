import RotationChainsPrimeAvoidance
import Mathlib.NumberTheory.ArithmeticFunction.Moebius
import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots

/-!
# Integer closed-chain criterion from the regular-polygon sieve

The integer coefficients of the test arise by eliminating nonunit
multipliers. Every geometric sum in the argument is a regular polygon.
This complements the closed-chain classification of Paper XV.
-/

namespace PrimePolygonNormalForm

open scoped BigOperators ArithmeticFunction.Moebius

/-- The integer from the signed count of regular polygons. -/
def coefficient (n k : ℕ) : ℤ :=
  ∑ d ∈ n.divisors, if n ∣ d*k then μ d * (n/d : ℕ) else 0

private theorem moebius_indicator {n : ℕ} (hn : n ≠ 0) (m : ℕ) :
    (∑ d ∈ n.divisors, if d ∣ m then μ d else 0) =
      if m.Coprime n then 1 else 0 := by
  have hf : n.divisors.filter (fun d => d ∣ m) = (n.gcd m).divisors := by
    ext d
    simp only [Finset.mem_filter, Nat.mem_divisors, hn, ne_eq,
      Nat.gcd_ne_zero_left hn, not_false_eq_true, and_true]
    exact ⟨fun h => Nat.dvd_gcd h.1 h.2,
      fun h => ⟨dvd_trans h (Nat.gcd_dvd_left _ _), dvd_trans h (Nat.gcd_dvd_right _ _)⟩⟩
  rw [← Finset.sum_filter, hf]
  have h := congrArg (fun f : ArithmeticFunction ℤ => f (n.gcd m))
    ArithmeticFunction.moebius_mul_coe_zeta
  simpa only [ArithmeticFunction.coe_mul_zeta_apply, ArithmeticFunction.one_apply,
    Nat.Coprime, Nat.gcd_comm n m] using h

private theorem sum_multiples {A : Type*} [AddCommMonoid A]
    (F : ℕ → A) {n d : ℕ} (hd0 : 0 < d) (hd : d ∣ n) :
    (∑ j ∈ (Finset.range n).filter (fun j => d ∣ j), F j) =
      ∑ j ∈ Finset.range (n/d), F (d*j) := by
  obtain ⟨q,rfl⟩ := hd
  rw [Nat.mul_div_cancel_left _ hd0]
  symm
  apply Finset.sum_bij (fun j _ => d*j)
  · intro j hj
    exact Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr (Nat.mul_lt_mul_of_pos_left (Finset.mem_range.mp hj) hd0), dvd_mul_right _ _⟩
  · intro a ha b hb he
    exact Nat.eq_of_mul_eq_mul_left hd0 he
  · intro b hb
    obtain ⟨j,rfl⟩ := (Finset.mem_filter.mp hb).2
    have hj : j < q :=
      (Nat.mul_lt_mul_left hd0).mp (Finset.mem_range.mp (Finset.mem_filter.mp hb).1)
    exact ⟨j,Finset.mem_range.mpr hj,rfl⟩
  · intro j hj
    rfl

variable {K : Type*} [Field K] [CharZero K]

omit [CharZero K] in
/-- A run through the multiples of a divisor is a regular polygon, except
when all directions coincide. -/
theorem polygon_sum {n d : ℕ} {z : K} (hz : IsPrimitiveRoot z n)
    (hd : d ∣ n) (k : ℕ) :
    (∑ j ∈ Finset.range (n/d), z^(d*j*k)) =
      if n ∣ d*k then ((n/d : ℕ) : K) else 0 := by
  have hrewrite (j : ℕ) : z^(d*j*k) = (z^(d*k))^j := by
    rw [← pow_mul, Nat.mul_right_comm]
  simp_rw [hrewrite]
  by_cases h : n ∣ d*k
  · simp [h, (hz.pow_eq_one_iff_dvd _).mpr h]
  · simp only [ite_eq_right h]
    have hne : z^(d*k) ≠ 1 := fun he => h ((hz.pow_eq_one_iff_dvd _).mp he)
    have hpow : (z^(d*k))^(n/d) = 1 := by
      rw [← pow_mul, Nat.mul_right_comm, Nat.mul_div_cancel' hd, pow_mul,
        hz.pow_eq_one, one_pow]
    have he := geom_sum_mul (z^(d*k)) (n/d)
    rw [hpow,sub_self] at he
    exact (mul_eq_zero.mp he).resolve_right (sub_ne_zero.mpr hne)

/-- The sum of the unit powers of any direction is an ordinary integer,
given explicitly by the regular-polygon sieve. -/
theorem unit_sum_eq_integer {n : ℕ} {z : K} (hn : 0 < n)
    (hz : IsPrimitiveRoot z n) (k : ℕ) :
    (∑ m ∈ (Finset.range n).filter (fun m => m.Coprime n), z^(m*k)) =
      (coefficient n k : K) := by
  classical
  calc
    _ = ∑ m ∈ Finset.range n,
        (∑ d ∈ n.divisors, if d ∣ m then (μ d : K) else 0) * z^(m*k) := by
      rw [Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro m hm
      have hi := congrArg (fun a : ℤ => (a : K)) (moebius_indicator hn.ne' m)
      push_cast at hi
      rw [hi]
      split <;> simp
    _ = ∑ d ∈ n.divisors, (μ d : K) *
        ∑ m ∈ (Finset.range n).filter (fun m => d ∣ m), z^(m*k) := by
      simp_rw [Finset.sum_mul]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro d hd
      rw [Finset.mul_sum,Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro m hm
      split <;> simp_all
    _ = _ := by
      unfold coefficient
      push_cast
      apply Finset.sum_congr rfl
      intro d hd
      have hdn := Nat.dvd_of_mem_divisors hd
      have hd0 := Nat.pos_of_mem_divisors hd
      rw [sum_multiples _ hd0 hdn, polygon_sum hz hdn]
      split <;> simp_all

private def direction {n : ℕ} (z : K) (j : ZMod n) : K := z^j.val

omit [CharZero K] in
private theorem direction_add {n : ℕ} [NeZero n] {z : K} (hz : z^n=1)
    (j k : ZMod n) : direction z (j+k) = direction z j * direction z k := by
  simp only [direction, ZMod.val_add, ← pow_eq_pow_mod _ hz, pow_add]

omit [CharZero K] in
private theorem direction_nsmul {n : ℕ} [NeZero n] {z : K} (hz : z^n=1)
    (m : ℕ) (j : ZMod n) : direction z (m • j) = z^(m*j.val) := by
  have h := map_pow (RotationChains.cyclicRotation z hz) (Multiplicative.ofAdd j) m
  change direction z (m • j) = (z^j.val)^m at h
  rw [h,← pow_mul,Nat.mul_comm]

private theorem unit_trace {n : ℕ} [NeZero n] {z : K}
    (hz : IsPrimitiveRoot z n) (k : ZMod n) :
    (∑ m ∈ (Finset.range n).filter (fun m => m.Coprime n), direction z (m • k)) =
      (coefficient n k.val : K) := by
  simpa only [direction_nsmul hz.pow_eq_one] using
    unit_sum_eq_integer (Nat.pos_of_ne_zero (NeZero.ne n)) hz k.val

omit [CharZero K] in
/-- A complete circular sum vanishes unless the multiplier is zero. -/
private theorem direction_sum_mul {n : ℕ} [NeZero n] {z : K}
    (hz : IsPrimitiveRoot z n) (a : ZMod n) :
    (∑ j : ZMod n, direction z (a*j)) = if a = 0 then (n : K) else 0 := by
  classical
  by_cases ha : a = 0
  · simp [ha,direction]
  · simp only [ite_eq_right ha]
    have hne : direction z a ≠ 1 := by
      intro he
      have hd := (hz.pow_eq_one_iff_dvd _).mp he
      have hzero : a.val = 0 :=
        (Nat.mod_eq_of_lt (ZMod.val_lt a)).symm.trans (Nat.mod_eq_zero_of_dvd hd)
      exact ha ((ZMod.val_eq_zero a).mp hzero)
    have hshift : (∑ j : ZMod n, direction z (a*(j+1))) =
        ∑ j : ZMod n, direction z (a*j) :=
      Equiv.sum_comp (Equiv.addRight (1 : ZMod n)) (fun j => direction z (a*j))
    have hmul : (∑ j : ZMod n, direction z (a*j))*direction z a =
        ∑ j : ZMod n, direction z (a*j) := by
      rw [Finset.sum_mul, ← hshift]
      apply Finset.sum_congr rfl
      intro j _
      rw [mul_add,mul_one,direction_add hz.pow_eq_one]
    have he : (∑ j : ZMod n, direction z (a*j))*(direction z a-1) = 0 := by
      linear_combination hmul
    exact (mul_eq_zero.mp he).resolve_right (sub_ne_zero.mpr hne)

/-- The two successive circular averages recover n copies of the original
direction. This is the inverse direction of the integer test. -/
private theorem weighted_trace {n : ℕ} [NeZero n] {z : K} (hn : 1 < n)
    (hz : IsPrimitiveRoot z n) (j : ZMod n) :
    (∑ h : ZMod n, (coefficient n (j-h).val : K)*direction z h) =
      (n : K)*direction z j := by
  classical
  simp_rw [← unit_trace hz, Finset.sum_mul]
  rw [Finset.sum_comm]
  calc
    _ = ∑ m ∈ (Finset.range n).filter (fun m => m.Coprime n),
          direction z (m • j) *
            ∑ h : ZMod n, direction z (((1 : ZMod n) - (m : ZMod n))*h) := by
      apply Finset.sum_congr rfl
      intro m hm
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro h _
      rw [← direction_add hz.pow_eq_one, ← direction_add hz.pow_eq_one]
      congr 1
      simp only [nsmul_eq_mul]
      ring
    _ = _ := by
      rw [Finset.sum_eq_single 1]
      · simp [direction,mul_comm]
      · intro m hm hne
        have hne' : (1 : ZMod n) - (m : ZMod n) ≠ 0 := by
          intro he
          apply hne
          have hv := Finset.mem_range.mp (Finset.mem_filter.mp hm).1
          have hval := congrArg ZMod.val (sub_eq_zero.mp he)
          have h1 : (1 : ZMod n).val = 1 := ZMod.val_one'' (by omega)
          rw [h1,ZMod.val_natCast_of_lt hv] at hval
          exact hval.symm
        rw [direction_sum_mul hz,ite_eq_right hne',mul_zero]
      · intro hmem
        exact (hmem (by simp [hn])).elim

private theorem closed_power {n : ℕ} [NeZero n] {z : K}
    (hz : z^n = 1) (c : ZMod n → ℤ)
    (h : ∑ j : ZMod n, (c j : K)*direction z j = 0)
    (m : ℕ) (hm : m.Coprime n) :
    ∑ j : ZMod n, (c j : K)*direction z (m • j) = 0 := by
  have hrot (j : ZMod n) :
      ∃ T : K →+ K, ∀ k : ZMod n, T (direction z k) = direction z (j+k) := by
    refine ⟨{toFun := fun v => direction z j * v
             map_zero' := by simp
             map_add' := fun a b => mul_add _ _ _}, ?_⟩
    intro k
    exact (direction_add hz j k).symm
  have h' : ∑ j : ZMod n, c j • direction z j = 0 := by
    simpa only [zsmul_eq_mul] using h
  simpa only [zsmul_eq_mul] using
    RotationChains.cyclic_additive_signed_sum_substitution (direction z) hrot m hm c h'

/-- Closure is exactly the integer test at every rotated reference direction.
The field is used only to express the regular polygon displacement. -/
theorem closed_iff_integer_sieve {n : ℕ} [NeZero n] {z : K}
    (hn : 1 < n) (hz : IsPrimitiveRoot z n) (c : ZMod n → ℤ) :
    (∑ j : ZMod n, (c j : K)*z^j.val = 0) ↔
      ∀ h : ZMod n, ∑ j : ZMod n, c j * coefficient n (j-h).val = 0 := by
  classical
  change (∑ j : ZMod n, (c j : K)*direction z j = 0) ↔ _
  constructor
  · intro hx h
    have he : ((∑ j : ZMod n, c j * coefficient n (j-h).val : ℤ) : K) = 0 := by
      push_cast
      simp_rw [← unit_trace hz, Finset.mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_eq_zero
      intro m hm
      have hm' := (Finset.mem_filter.mp hm).2
      have hpow := closed_power hz.pow_eq_one c hx m hm'
      calc
        _ = direction z (-(m • h)) *
            ∑ j : ZMod n, (c j : K)*direction z (m • j) := by
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro j _
          rw [nsmul_sub,sub_eq_add_neg,direction_add hz.pow_eq_one]
          ring
        _ = 0 := by rw [hpow,mul_zero]
    exact_mod_cast he
  · intro h
    have he : ∑ h : ZMod n,
        ((∑ j : ZMod n, c j * coefficient n (j-h).val : ℤ) : K)*direction z h = 0 := by
      simp [h]
    push_cast at he
    simp_rw [Finset.sum_mul, mul_assoc] at he
    rw [Finset.sum_comm] at he
    simp_rw [← Finset.mul_sum, weighted_trace hn hz] at he
    have heq : (∑ j : ZMod n, (c j : K)*((n : K)*direction z j)) =
        (n : K)*∑ j : ZMod n, (c j : K)*direction z j := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      ring
    rw [heq] at he
    exact (mul_eq_zero.mp he).resolve_left (Nat.cast_ne_zero.mpr (by omega))

#print axioms unit_sum_eq_integer
#print axioms closed_iff_integer_sieve

end PrimePolygonNormalForm
