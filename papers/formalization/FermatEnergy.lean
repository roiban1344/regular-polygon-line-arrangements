import Mathlib.Algebra.Group.Subgroup.Basic
import Mathlib.Basic.Finite.Prod
import Mathlib.Tactic

/-!
# Energy normalization for a multiplicative subgroup

Combinatorial part of the prime-degree Fermat-surface formula (note 39).
The subgroup consists of units of the field of residues. No cohomology
or purity theorem is assumed in these algebraic and counting lemmas.
-/

namespace FermatEnergy
variable {F : Type*} [Field F] (H : Subgroup Fˣ)

def value (a : H) : F := ((a : Fˣ) : F)

@[simp] theorem value_one : value H 1 = 1 := rfl
@[simp] theorem value_mul (a b : H) :
    value H (a * b) = value H a * value H b := rfl
theorem value_ne_zero (a : H) : value H a ≠ 0 := (a : Fˣ).ne_zero
theorem value_injective : Function.Injective (value H) := by
  intro a b hab
  exact Subtype.ext (Units.ext hab)

/-- Ordered quadruples counted by the additive energy. -/
def EnergyTuple :=
  { x : H × H × H × H //
      value H x.1 + value H x.2.1 = value H x.2.2.1 + value H x.2.2.2 }

/-- The same additive equation with first entry normalized to one. -/
def NormalizedTuple :=
  { x : H × H × H //
      1 + value H x.1 = value H x.2.1 + value H x.2.2 }

/-- Divide every entry by the first (which is always a unit). -/
def energyEquiv : EnergyTuple H ≃ H × NormalizedTuple H where
  toFun x :=
    let a := x.1.1
    ⟨a, ⟨(a⁻¹ * x.1.2.1, a⁻¹ * x.1.2.2.1, a⁻¹ * x.1.2.2.2), by
      have ha : value H a⁻¹ * value H a = 1 := by
        rw [← value_mul, inv_mul_cancel, value_one]
      simp only [value_mul]
      have hx := x.2
      change value H a + value H x.1.2.1 =
        value H x.1.2.2.1 + value H x.1.2.2.2 at hx
      linear_combination value H a⁻¹ * hx - ha⟩⟩
  invFun y :=
    ⟨(y.1, y.1 * y.2.1.1, y.1 * y.2.1.2.1, y.1 * y.2.1.2.2), by
      simp only [value_mul]
      linear_combination value H y.1 * y.2.2⟩
  left_inv x := by
    apply Subtype.ext
    simp
  right_inv y := by
    rcases y with ⟨a, y⟩
    apply Prod.ext
    · rfl
    · apply Subtype.ext
      simp

/-- In the notation of note 39, E(H) = |H| T. -/
theorem energy_factorization :
    Nat.card (EnergyTuple H) = Nat.card H * Nat.card (NormalizedTuple H) := by
  rw [Nat.card_congr (energyEquiv H), Nat.card_prod]

/-- In a finite nonempty subgroup, T is exactly E(H)/|H|. -/
theorem normalized_energy [Finite H] :
    Nat.card (EnergyTuple H) / Nat.card H = Nat.card (NormalizedTuple H) := by
  rw [energy_factorization]
  have hp : 0 < Nat.card H := Nat.card_pos
  exact Nat.mul_div_cancel_left _ hp

section SymmetricEnergy

variable {G : Type*} [AddCommGroup G] (S : Set G)
variable (hs : ∀ x ∈ S, -x ∈ S)

/-- Four entries in the signature graph of note 40 with total sum zero. -/
def ZeroSumTuple :=
  { x : S × S × S × S //
      (x.1 : G) + (x.2.1 : G) + (x.2.2.1 : G) + (x.2.2.2 : G) = 0 }

/-- The additive energy equation on the same set. -/
def AddEnergyTuple :=
  { x : S × S × S × S //
      (x.1 : G) + (x.2.1 : G) = (x.2.2.1 : G) + (x.2.2.2 : G) }

/-- Negating the last two entries identifies the two counting problems. -/
def symmetricEnergyEquiv : ZeroSumTuple S ≃ AddEnergyTuple S where
  toFun x := ⟨(x.1.1, x.1.2.1, ⟨- (x.1.2.2.1 : G), hs _ x.1.2.2.1.2⟩,
    ⟨- (x.1.2.2.2 : G), hs _ x.1.2.2.2.2⟩), by
      change (x.1.1 : G) + (x.1.2.1 : G) =
        -(x.1.2.2.1 : G) + -(x.1.2.2.2 : G)
      have h := x.2
      have h' : (x.1.1 : G) + (x.1.2.1 : G) +
          ((x.1.2.2.1 : G) + (x.1.2.2.2 : G)) = 0 := by simpa [add_assoc] using h
      rw [← neg_add]
      exact eq_neg_of_add_eq_zero_left h' ⟩
  invFun x := ⟨(x.1.1, x.1.2.1, ⟨- (x.1.2.2.1 : G), hs _ x.1.2.2.1.2⟩,
    ⟨- (x.1.2.2.2 : G), hs _ x.1.2.2.2.2⟩), by
      change (x.1.1 : G) + (x.1.2.1 : G) + -(x.1.2.2.1 : G) + -(x.1.2.2.2 : G) = 0
      rw [x.2]
      abel⟩
  left_inv x := by
    apply Subtype.ext
    simp
  right_inv x := by
    apply Subtype.ext
    simp

include hs in
theorem symmetric_zero_sum_eq_energy :
    Nat.card (ZeroSumTuple S) = Nat.card (AddEnergyTuple S) :=
  Nat.card_congr (symmetricEnergyEquiv S hs)

end SymmetricEnergy

#print axioms symmetric_zero_sum_eq_energy

#print axioms energy_factorization
#print axioms normalized_energy

end FermatEnergy
