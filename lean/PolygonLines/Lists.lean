/-!
# Lists of exponents

Computations on lists of natural numbers (exponents of roots of unity) that the kernel evaluates in
`Table107Data`. Their meaning is explained in `PolygonLines.Enum`. This file imports nothing, so that
checking the computations does not load Mathlib.
-/

namespace PolygonLines

/-- Insertion into a sorted list. -/
def ins (a : Nat) : List Nat → List Nat
  | [] => [a]
  | b :: l => if a ≤ b then a :: b :: l else b :: ins a l

/-- Insertion sort (a simple structural recursion, which the kernel evaluates well). -/
def isort : List Nat → List Nat
  | [] => []
  | a :: l => ins a (isort l)

/-- The part `-(T - {v})` of `(R_p : T, …)` for `T` with exponents `R` with respect to `ω ^ p`, where
`v` has exponent `e0`, rotated so that `v = 1`, with exponents with respect to `ω` (`M = N p`). -/
def dpart (M N p : Nat) (R : List Nat) (e0 : Nat) : List Nat :=
  isort ((R.erase e0).map (fun e => (p * (e + N - e0) + M / 2) % M))

/-- Removes repeated entries. -/
def dedupL : List (List Nat) → List (List Nat)
  | [] => []
  | a :: l => if l.contains a then dedupL l else a :: dedupL l

/-- The possible parts of one class: `{1}` (exponent `0`) and the parts `-(T - {v})` of length at
most `maxD`. -/
def derived (M N p maxD : Nat) (L : List (List Nat)) : List (List Nat) :=
  dedupL ([0] :: (L.filter (fun R => R.length ≤ maxD + 1)).flatMap
    (fun R => R.map (dpart M N p R)))

/-- The lists of `k` parts from `D` with total length at most `B`, each part nonempty. -/
def choices (D : List (List Nat)) : Nat → Nat → List (List (List Nat))
  | 0, _ => [[]]
  | k + 1, B => D.flatMap (fun d =>
      if d.length + k ≤ B then (choices D k (B - d.length)).map (d :: ·) else [])

/-- The parts `ds` put into the classes `ω ^ (N b)`. -/
def combine (M N : Nat) (ds : List (List Nat)) : List Nat :=
  (List.range ds.length).flatMap (fun b => (ds.getD b []).map (fun x => (x + N * b) % M))

/-- The relations `(R_p : T, …)` with parts from `D`, as sorted lists of exponents. -/
def gen (M N p : Nat) (D : List (List Nat)) : List (List Nat) :=
  (choices D p 12).map (fun ds => isort (combine M N ds))

/-- The lists `L` with exponents with respect to `ω ^ p`, written with respect to `ω`. -/
def lift (p : Nat) (L : List (List Nat)) : List (List Nat) := L.map (fun R => R.map (p * ·))

/-- `R'` is `R` rotated by `ω ^ t`. -/
def rotEq (M : Nat) (R R' : List Nat) (t : Nat) : Bool := isort (R.map (fun e => (e + t) % M)) == R'

/-- Each list of `G` is a rotation of a list of `L`; the certificate gives the index and the
rotation. -/
def certCheck (M : Nat) (L : List (List Nat)) : List (List Nat) → List (Nat × Nat) → Bool
  | [], [] => true
  | R :: G, (i, t) :: c => decide (i < L.length) && rotEq M (L.getD i []) R t && certCheck M L G c
  | _, _ => false

end PolygonLines
