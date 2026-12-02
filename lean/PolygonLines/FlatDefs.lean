/-!
# Flats and certificates: definitions

Computations evaluated by the kernel (this file imports nothing). A *row* is a list of integers
`[w₁, …, w_d, c]`; at the scale `n` its *residual* at the positions `p` is `Σ wᵢ pᵢ + c n`. A *flat* is
a list of rows; the positions `p` lie on it at the scale `n` when every residual is `0`. The
*simplex rows* of dimension `d` express `0 < p₁ < ⋯ < p_d < n` as positive residuals. The meaning of
the checks is in `PolygonLines.Flat`.
-/

namespace PolygonLines.FL

/-- `Σ aᵢ bᵢ`. -/
def dot : List Int → List Int → Int
  | a :: l, b :: m => a * b + dot l m
  | _, _ => 0

/-- `x + y` (componentwise, truncated to the shorter list). -/
def addV : List Int → List Int → List Int
  | a :: l, b :: m => (a + b) :: addV l m
  | _, _ => []

/-- `k x`. -/
def smulV (k : Int) (x : List Int) : List Int := x.map (fun a => k * a)

/-- The zero vector of length `m`. -/
def zeroV (m : Nat) : List Int := List.replicate m 0

/-- `Σ μᵢ rowᵢ` (vectors of length `m`). -/
def combo (m : Nat) : List Int → List (List Int) → List Int
  | μ :: μs, r :: rs => addV (smulV μ r) (combo m μs rs)
  | _, _ => zeroV m

/-- The simplex rows of dimension `d`: `p₁ > 0`, `p_{i+1} - p_i > 0`, `n - p_d > 0`. -/
def simplexRows (d : Nat) : List (List Int) :=
  ((List.range d).map (fun i => (List.range (d + 1)).map (fun k =>
    if k = i then 1 else if k + 1 = i then -1 else 0))) ++
  [(List.range (d + 1)).map (fun k => if k = d then 1 else if k + 1 = d then -1 else 0)]

/-- Every entry is `0`. -/
def allZero (x : List Int) : Bool := x.all (fun a => a == 0)

/-- Every entry is nonnegative. -/
def allNonneg (x : List Int) : Bool := x.all (fun a => decide (0 ≤ a))

/-- A row of `B` is `D⁻¹ Σ μᵢ Aᵢ`. -/
def checkComb (m : Nat) (A : List (List Int)) (b : List Int) (D : Int) (μ : List Int) : Bool :=
  D != 0 && b.length == m && smulV D b == combo m μ A

/-- Every row of `B` is a combination of the rows of `A` (so `A ⊆ B`). -/
def checkSub (m : Nat) (A B : List (List Int)) (cert : List (Int × List Int)) : Bool :=
  B.length == cert.length && (List.zip B cert).all (fun x => checkComb m A x.1 x.2.1 x.2.2)

/-- No positions at a positive scale lie on `A`: `Σ μᵢ Aᵢ = (0, …, 0, c)` with `c ≠ 0`. -/
def checkIncons (m : Nat) (A : List (List Int)) (μ : List Int) : Bool :=
  let v := combo m μ A
  v.length == m && allZero (v.take (m - 1)) && v.getD (m - 1) 0 != 0

/-- No positions of the open simplex lie on `A` (Farkas): `Σ μᵢ Aᵢ + Σ νⱼ Sⱼ = (0, …, 0, c)` with `c ≤ 0`,
`ν ≥ 0`, `ν ≠ 0`. -/
def checkFarkas (d : Nat) (A : List (List Int)) (μ ν : List Int) : Bool :=
  let v := addV (combo (d + 1) μ A) (combo (d + 1) ν (simplexRows d))
  allNonneg ν && !allZero ν && ν.length == d + 1 && v.length == d + 1 &&
    allZero (v.take d) && decide (v.getD d 0 ≤ 0)

/-- `t` is nonnegative on the positions of the open simplex on `A`: `t = Σ μᵢ Aᵢ + Σ νⱼ Sⱼ`, `ν ≥ 0`. -/
def checkBound (d : Nat) (A : List (List Int)) (t μ ν : List Int) : Bool :=
  allNonneg ν && ν.length == d + 1 && t.length == d + 1 &&
    t == addV (combo (d + 1) μ A) (combo (d + 1) ν (simplexRows d))

end PolygonLines.FL
