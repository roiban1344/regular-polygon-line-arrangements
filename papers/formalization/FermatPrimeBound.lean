import Mathlib.Tactic

/-! The power-sum obstruction used to bound a reflected intersection of a
multiplicative subgroup with its translate in the prime-degree proof. -/
namespace FermatPrimeBound

variable {F : Type*} [Field F]

/-- If the sum and cube-sum defects have the specified values, a missing
nonzero element is incompatible with the subgroup cardinality `f ≠ -1`.
The prime-field application uses `f` equal to the subgroup cardinality. -/
theorem reflected_defect_impossible {a b x f : F}
    (ha : a ≠ 0) (hx : x ≠ 0) (hf : f ≠ 0) (hfn : f ≠ -1)
    (hpair : a + b = x) (hlinear : b - a = f * x)
    (hcubic : b ^ 3 - a ^ 3 = f * x ^ 3) : False := by
  have hdiff : b - a ≠ 0 := by
    rw [hlinear]
    exact mul_ne_zero hf hx
  have hprod : (b - a) * (a * b) = 0 := by
    rw [← hpair] at hlinear hcubic
    linear_combination (a + b) ^ 2 * hlinear - hcubic
  have hb : b = 0 := by
    exact (mul_eq_zero.mp ((mul_eq_zero.mp hprod).resolve_left hdiff)).resolve_left ha
  subst b
  have hxa : x = a := by simpa using hpair.symm
  subst x
  apply hfn
  apply mul_right_cancel₀ ha
  linear_combination -hlinear

#print axioms reflected_defect_impossible

end FermatPrimeBound
