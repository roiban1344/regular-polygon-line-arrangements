import ElementaryCountFinal

/-!
# The printed intersection formulas from the signed contribution data

This proves the arithmetic identities for I and X in §1. The left sides
are defined from the exported counting contributions and the geometric
pair/baseline terms in §5. Identifying these inputs with actual complete
affine catalogues and their multiplicities remains a separate geometric
and enumeration step.
-/

namespace ElementaryCountCore

def interiorPairNormalized (n : ℤ) : ℚ :=
  ((n:ℚ)-1)*(n-2)*(n-3)/24 - ((n:ℚ)/8-1/4)*delta 2 n

def exteriorPairNormalized (n : ℤ) : ℚ :=
  ((n:ℚ)-1)*(n-2)*(n-3)/12 - ((n:ℚ)/2-1)^2/2

def exteriorBaselineNormalized (n : ℤ) : ℚ :=
  3*(n:ℚ)^2/16-2*n+13/4+(7/4)*delta 4 n+2*delta 6 n

/-- The normalized moments and the center term reproduce exactly the
printed interior formula, including all odd orders. -/
def interiorFromCertificates (n : ℤ) : ℚ :=
  delta 2 n + (n:ℚ)*(interiorPairNormalized n +
    (interiorMomentCorrection n : ℚ)/20160)

/-- The exterior baseline accounts for the nine geometric planes, while
the other signed contributions come from the exported catalogue. -/
def exteriorEvenFromCertificates (n : ℤ) : ℚ :=
  (n:ℚ)*(exteriorPairNormalized n - 2*exteriorBaselineNormalized n +
    (exteriorMomentCorrection n : ℚ)/48)

/-- For odd n, there are only double points: two pairs per four vertices,
less n direction classes of (n-1)/2 parallel lines each. -/
def exteriorOddFromPairs (n : ℤ) : ℚ :=
  let x : ℚ := n
  x*((x-1)*(x-2)*(x-3)/12-(x-1)*(x-3)/8)

def exteriorFromCertificates (n : ℤ) : ℚ :=
  if n%2=0 then exteriorEvenFromCertificates n else exteriorOddFromPairs n

def interiorFormula (n : ℤ) : ℚ :=
  let x : ℚ := n
  x*(x-1)*(x-2)*(x-3)/24 +
    (-5*x^3+45*x^2-70*x+24)/24*delta 2 n -
    3/2*x*delta 4 n + (-45*x^2+262*x)/6*delta 6 n +
    x*(42*delta 12 n+60*delta 18 n+35*delta 24 n-38*delta 30 n-
      82*delta 42 n-330*delta 60 n-144*delta 84 n-96*delta 90 n-
      144*delta 120 n-96*delta 210 n)

def exteriorEvenFormula (n : ℤ) : ℚ :=
  let x : ℚ := n
  x*(x^3/12-x^2+65*x/12-15/2-(7/2)*delta 4 n+
    (71-25*x/2)*delta 6 n+74*delta 12 n+108*delta 18 n+
    68*delta 24 n-40*delta 30 n-104*delta 42 n-546*delta 60 n-
    240*delta 84 n-144*delta 90 n-240*delta 120 n-144*delta 210 n)

/-- The exterior formula of Theorem 1, valid for both parities. -/
def exteriorFormula (n : ℤ) : ℚ :=
  let x : ℚ := n
  x*(x-1)*(x-3)*(2*x-7)/24 - x*(3*x^2-32*x+53)/8*delta 2 n -
    7*x/2*delta 4 n + x*(71-25*x/2)*delta 6 n +
    x*(74*delta 12 n+108*delta 18 n+68*delta 24 n-40*delta 30 n-
      104*delta 42 n-546*delta 60 n-240*delta 84 n-144*delta 90 n-
      240*delta 120 n-144*delta 210 n)

theorem exterior_formula_even (n : ℤ) (heven : n%2=0) :
    exteriorFormula n = exteriorEvenFormula n := by
  have h : delta 2 n = 1 := by simp [delta,heven]
  simp only [exteriorFormula,exteriorEvenFormula,h]
  ring

theorem exterior_formula_odd (n : ℤ) (hodd : n%2≠0) :
    exteriorFormula n = exteriorOddFromPairs n := by
  have hzero (d : ℤ) (hd : 2 ∣ d) : delta d n = 0 := by
    have h : n%d ≠ 0 := fun h =>
      hodd (Int.emod_eq_zero_of_dvd (dvd_trans hd (Int.dvd_of_emod_eq_zero h)))
    simp [delta,h]
  simp (disch := decide) [exteriorFormula,exteriorOddFromPairs,hzero]
  ring

theorem interior_formula_from_certificates (n : ℤ) :
    interiorFromCertificates n = interiorFormula n := by
  rw [interiorFromCertificates,interior_correction,cast_targetSum]
  simp [interiorPairNormalized,interiorFinalCoefficients,interiorFormula]
  ring

theorem exterior_even_formula_from_certificates (n : ℤ) (heven : n%2=0) :
    exteriorEvenFromCertificates n = exteriorEvenFormula n := by
  rw [exteriorEvenFromCertificates,exterior_correction n heven,cast_targetSum]
  simp [exteriorPairNormalized,exteriorBaselineNormalized,exteriorFinalCoefficients,
    exteriorEvenFormula]
  ring_nf <;> simp

theorem exterior_formula_from_certificates (n : ℤ) :
    exteriorFromCertificates n = exteriorFormula n := by
  by_cases heven : n%2=0
  · simp only [exteriorFromCertificates,heven,↓reduceIte,
      exterior_even_formula_from_certificates n heven,exterior_formula_even n heven]
  · simp only [exteriorFromCertificates,heven,↓reduceIte,exterior_formula_odd n heven]

#print axioms interior_formula_from_certificates
#print axioms exterior_formula_even
#print axioms exterior_formula_odd
#print axioms exterior_formula_from_certificates

end ElementaryCountCore
