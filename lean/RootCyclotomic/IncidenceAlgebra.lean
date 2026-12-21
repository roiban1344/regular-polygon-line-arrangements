import Mathlib.Tactic

/-!
# Incidence identities

Algebraic content of the endpoint involution (Paper I supplement) and
the opposite-edge scaling argument for the coefficient field (Paper XI).
-/

namespace PaperXI.Incidence

variable {F : Type*} [Field F]

/-- In geometric applications q is the complex conjugate of p. -/
def partner (p q z : F) : F := (p - z) / (1 - q * z)

theorem chord_equation_iff_partner {p q a b : F} (h : 1 - q * a ≠ 0) :
    p + a * b * q = a + b ↔ b = partner p q a := by
  unfold partner
  rw [eq_div_iff h]
  constructor <;> intro he <;> linear_combination -he

theorem partner_denominator {p q z : F} (h : 1 - q * z ≠ 0) :
    1 - q * partner p q z = (1 - p * q) / (1 - q * z) := by
  unfold partner
  field_simp
  ring

theorem partner_ne_p {p q z : F} (hpq : 1 - p * q ≠ 0)
    (hz : 1 - q * z ≠ 0) (hne : z ≠ 0) :
    partner p q z ≠ p := by
  intro he
  rw [partner, div_eq_iff hz] at he
  have key : z * (1 - p * q) = 0 := by linear_combination -he
  exact (mul_ne_zero hne hpq) key

theorem partner_involutive {p q z : F} (hpq : 1 - p * q ≠ 0)
    (hz : 1 - q * z ≠ 0) :
    partner p q (partner p q z) = z := by
  have hnext : 1 - q * partner p q z ≠ 0 := by
    rw [partner_denominator hz]
    exact div_ne_zero hpq hz
  change (p - partner p q z) / (1 - q * partner p q z) = z
  rw [div_eq_iff hnext]
  have hmul : partner p q z * (1 - q * z) = p - z := by
    unfold partner
    exact div_mul_cancel₀ _ hz
  linear_combination -hmul

/-- The inversion relation for the polar point: its partner is the reflection
of the original partner, provided the two Möbius denominators are nonzero. -/
theorem inverted_partner {p q z : F} (hp : p ≠ 0) (hq : q ≠ 0)
    (hz : 1 - q * z ≠ 0) (hnot : p - z ≠ 0) :
    partner q⁻¹ p⁻¹ z = (p / q) / partner p q z := by
  unfold partner
  field_simp

section Opposite

variable {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]

/-- The four equal incident products imply equality on opposite edges.
The positivity assumption is satisfied by conjugate squared chord lengths. -/
theorem opposite_scalings {a b c d e f : R}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (_hd : 0 < d) (_he : 0 < e) (hf : 0 < f)
    (h12 : a * b * c = a * d * e)
    (h13 : a * b * c = b * d * f)
    (h14 : a * b * c = c * e * f) :
    a = f ∧ b = e ∧ c = d := by
  have h₁ : b * c = d * e := mul_left_cancel₀ ha.ne' (by
    simpa only [mul_assoc] using h12)
  have h₂ : a * c = d * f := mul_left_cancel₀ hb.ne' (by
    linear_combination h13)
  have h₃ : a * b = e * f := mul_left_cancel₀ hc.ne' (by
    linear_combination h14)
  have hf2 : a * a = f * f := by
    apply mul_right_cancel₀ (mul_ne_zero hb.ne' hc.ne')
    calc
      a * a * (b * c) = (a * b) * (a * c) := by ring
      _ = (e * f) * (d * f) := by rw [h₂, h₃]
      _ = f * f * (d * e) := by ring
      _ = f * f * (b * c) := by rw [h₁]
  have haf : a = f := by nlinarith
  subst f
  have hbe : b = e := mul_left_cancel₀ ha.ne' (by simpa [mul_comm] using h₃)
  have hcd : c = d := mul_left_cancel₀ ha.ne' (by simpa [mul_comm] using h₂)
  exact ⟨rfl, hbe, hcd⟩

end Opposite

#print axioms chord_equation_iff_partner
#print axioms partner_involutive
#print axioms inverted_partner
#print axioms opposite_scalings

end PaperXI.Incidence
