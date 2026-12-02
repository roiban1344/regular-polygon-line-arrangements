import PolygonLines.FlatDefs

/-!
# A union of flats with Möbius coefficients: the checks

Computations evaluated by the kernel (this file imports only `FlatDefs`). The meaning is in
`PolygonLines.Union`. A closure element has its rows, a witness point `gn / gd` on it in the open
simplex, and a box (bounds of the coordinates on the open simplex, with certificates).
-/

namespace PolygonLines.FL

/-- A bound `bn / bd` of coordinate `c` with a certificate `(μ, ν)` (`checkBound`). -/
structure Bound where
  num : Int
  den : Int
  μ : List Int
  ν : List Int

/-- A certificate for a pair `(i, j)`, `i < j`, of incomparable closure elements whose boxes meet:
`kind = 0`: the rows of element `k` are combinations of the rows of `i` and `j` (`sub`);
`kind = 1`: the rows of `i` and `j` are inconsistent (`μ`); `kind = 2`: Farkas (`μ`, `ν`). -/
structure PairCert where
  j : Nat
  kind : Nat
  k : Nat
  sub : List (Int × List Int)
  μ : List Int
  ν : List Int

/-- An element of the closure: rows, a witness point `gn / gd`, a box, the larger elements with
inclusion certificates, and the pair certificates with later elements (sorted by `j`). -/
structure CElem where
  rows : List (List Int)
  gn : List Int
  gd : Nat
  lo : List Bound
  hi : List Bound
  sup : List (Nat × List (Int × List Int))
  pairs : List PairCert
  src : Nat
  srcCert : List (Int × List Int)

/-- The residual of a row at the rational point `gn / gd` (times `gd`). -/
def residAt (r gn : List Int) (gd : Nat) : Int := dot r (gn ++ [(gd : Int)])

/-- The point lies on the flat. -/
def onAt (A : List (List Int)) (gn : List Int) (gd : Nat) : Bool := A.all (fun r => residAt r gn gd == 0)

/-- `gn / gd` is in the open simplex. -/
def inSimplexAt (d : Nat) (gn : List Int) (gd : Nat) : Bool :=
  (simplexRows d).all (fun s => decide (0 < residAt s gn gd))

/-- The unit row `bd eₖ - bn e_n` (lower bound `pₖ ≥ (bn / bd) n`). -/
def lowRow (d k : Nat) (b : Bound) : List Int :=
  (List.range (d + 1)).map (fun i => if i = k then b.den else if i = d then -b.num else 0)

/-- The row `bn e_n - bd eₖ` (upper bound). -/
def highRow (d k : Nat) (b : Bound) : List Int :=
  (List.range (d + 1)).map (fun i => if i = k then -b.den else if i = d then b.num else 0)

/-- The checks of one closure element (rows of length `d + 1`, witness, box). -/
def checkCElem (d : Nat) (W : CElem) : Bool :=
  W.rows.all (fun r => r.length == d + 1) && W.gd != 0 && W.gn.length == d &&
  onAt W.rows W.gn W.gd && inSimplexAt d W.gn W.gd &&
  W.lo.length == d && W.hi.length == d &&
  (List.range d).all (fun k =>
    let b := W.lo.getD k ⟨0, 1, [], []⟩
    decide (0 < b.den) && checkBound d W.rows (lowRow d k b) b.μ b.ν) &&
  (List.range d).all (fun k =>
    let b := W.hi.getD k ⟨0, 1, [], []⟩
    decide (0 < b.den) && checkBound d W.rows (highRow d k b) b.μ b.ν)

/-- The boxes of two elements are separated in some coordinate. -/
def boxSep (d : Nat) (V W : CElem) : Bool :=
  (List.range d).any (fun k =>
    let h1 := V.hi.getD k ⟨0, 1, [], []⟩
    let l2 := W.lo.getD k ⟨0, 1, [], []⟩
    let h2 := W.hi.getD k ⟨0, 1, [], []⟩
    let l1 := V.lo.getD k ⟨0, 1, [], []⟩
    decide (h1.num * l2.den < l2.num * h1.den) || decide (h2.num * l1.den < l1.num * h2.den))

/-- The default element. -/
def CElem.dflt : CElem := ⟨[], [], 1, [], [], [], [], 0, []⟩

/-- `W i ⊆ W j` (declared): `i = j` or `j` is in the list of larger elements of `i`. -/
def leB (C : List CElem) (i j : Nat) : Bool :=
  i == j || (C.getD i CElem.dflt).sup.any (fun e => e.1 == j)

/-- The rows of a point `gn / gd`: `gd pₖ - gnₖ n = 0`. -/
def pointRows (d : Nat) (gn : List Int) (gd : Nat) : List (List Int) :=
  (List.range d).map (fun k => (List.range (d + 1)).map (fun i =>
    if i = k then (gd : Int) else if i = d then -(gn.getD k 0) else 0))

/-- Lexicographic order of rational points with positive denominators. -/
def ptLt : List Int → Nat → List Int → Nat → Bool
  | a :: l, d, b :: m, e => decide (a * e < b * d) || (decide (a * e = b * d) && ptLt l d m e)
  | _, _, _, _ => false

/-- The data of a union. -/
structure UnionData where
  d : Nat
  C : List CElem
  coef : List Int
  iso : List (List Int × Nat × Nat × List (Int × List Int))

/-- The checks of the closure elements. -/
def checkElems (u : UnionData) : Bool :=
  u.C.all (checkCElem u.d)

/-- The inclusions are certified, and the list of larger elements is strictly increasing. -/
def checkSup (u : UnionData) : Bool :=
  let m := u.C.length
  u.C.zipIdx.all (fun Vi =>
    Vi.1.sup.all (fun e => decide (e.1 < m) && e.1 != Vi.2 &&
      checkSub (u.d + 1) Vi.1.rows (u.C.getD e.1 CElem.dflt).rows e.2) &&
    (Vi.1.sup.zip Vi.1.sup.tail).all (fun ab => decide (ab.1.1 < ab.2.1)))

/-- Non-inclusions: the witness of `i` is not on `j` unless `j` is declared larger. -/
def checkNotSup (u : UnionData) (lo hi : Nat) : Bool :=
  u.C.zipIdx.all (fun Vi => !(decide (lo ≤ Vi.2) && decide (Vi.2 < hi)) ||
    u.C.zipIdx.all (fun Wj => Vi.2 == Wj.2 || Vi.1.sup.any (fun e => e.1 == Wj.2) ||
      !onAt Wj.1.rows Vi.1.gn Vi.1.gd))

/-- The Möbius coefficients. -/
def checkMob (u : UnionData) : Bool :=
  u.coef.length == u.C.length &&
  u.C.zipIdx.all (fun Vi =>
    u.coef.getD Vi.2 0 + (Vi.1.sup.map (fun e => u.coef.getD e.1 0)).sum == 1)

/-- The certificate of an incomparable pair. -/
def pairOK (u : UnionData) (V W : CElem) (i j : Nat) : Bool :=
  match V.pairs.find? (fun pc => pc.j == j) with
  | some pc =>
    if pc.kind = 0 then decide (pc.k < u.C.length) && leB u.C pc.k i && leB u.C pc.k j &&
      checkSub (u.d + 1) (V.rows ++ W.rows) (u.C.getD pc.k CElem.dflt).rows pc.sub
    else if pc.kind = 1 then checkIncons (u.d + 1) (V.rows ++ W.rows) pc.μ
    else checkFarkas u.d (V.rows ++ W.rows) pc.μ pc.ν
  | none => false

/-- Every pair `i < j` is comparable, separated by the boxes, or certified (for `lo ≤ i < hi`). -/
def checkPairs (u : UnionData) (lo hi : Nat) : Bool :=
  u.C.zipIdx.all (fun Vi => !(decide (lo ≤ Vi.2) && decide (Vi.2 < hi)) ||
    u.C.zipIdx.all (fun Wj => !(decide (Vi.2 < Wj.2)) ||
      Vi.1.sup.any (fun e => e.1 == Wj.2) || Wj.1.sup.any (fun e => e.1 == Vi.2) ||
      boxSep u.d Vi.1 Wj.1 || pairOK u Vi.1 Wj.1 Vi.2 Wj.2))

/-- The isolated points: in the open simplex, on no closure element, and strictly increasing. -/
def checkIso (u : UnionData) (lo hi : Nat) : Bool :=
  u.iso.zipIdx.all (fun qi => !(decide (lo ≤ qi.2) && decide (qi.2 < hi)) ||
    (qi.1.2.1 != 0 && qi.1.1.length == u.d && inSimplexAt u.d qi.1.1 qi.1.2.1 &&
      u.C.all (fun W => !onAt W.rows qi.1.1 qi.1.2.1)))

def checkIsoSorted (u : UnionData) : Bool :=
  (u.iso.zip u.iso.tail).all (fun ab => ptLt ab.1.1 ab.1.2.1 ab.2.1 ab.2.2.1)

/-- The union: every leaf flat lies in a closure element or is an isolated point (`tgt`), and every
closure element and isolated point lies in a leaf flat (`src`). -/
def checkLeaves (u : UnionData) (U : List (List (List Int)))
    (tgt : List (Nat × Nat × List (Int × List Int))) : Bool :=
  U.length == tgt.length && U.all (fun F => F.all (fun r => r.length == u.d + 1)) &&
  (U.zip tgt).all (fun Ft =>
    if Ft.2.1 = 0 then decide (Ft.2.2.1 < u.C.length) &&
      checkSub (u.d + 1) Ft.1 (u.C.getD Ft.2.2.1 CElem.dflt).rows Ft.2.2.2
    else decide (Ft.2.2.1 < u.iso.length) &&
      checkSub (u.d + 1) Ft.1
        (pointRows u.d (u.iso.getD Ft.2.2.1 ([], 1, 0, [])).1 (u.iso.getD Ft.2.2.1 ([], 1, 0, [])).2.1) Ft.2.2.2) &&
  u.C.all (fun V => decide (V.src < U.length) && checkSub (u.d + 1) V.rows (U.getD V.src []) V.srcCert) &&
  u.iso.all (fun q => decide (q.2.2.1 < U.length) &&
    checkSub (u.d + 1) (pointRows u.d q.1 q.2.1) (U.getD q.2.2.1 []) q.2.2.2)

end PolygonLines.FL

namespace PolygonLines.FL

/-- A row of a certificate `D b = Σ μᵢ Aᵢ` (for fast elaboration of data). -/
structure CRow where
  D : Int
  μ : List Int

/-- An isolated point with its source leaf and certificate (for fast elaboration of data). -/
structure IsoPt where
  gn : List Int
  gd : Nat
  src : Nat
  cert : List CRow

/-- A leaf target (for fast elaboration of data). -/
structure TgtEnt where
  kind : Nat
  idx : Nat
  cert : List CRow

def CRow.toPair (c : CRow) : Int × List Int := (c.D, c.μ)
def IsoPt.toTuple (p : IsoPt) : List Int × Nat × Nat × List (Int × List Int) :=
  (p.gn, p.gd, p.src, p.cert.map CRow.toPair)
def TgtEnt.toTuple (t : TgtEnt) : Nat × Nat × List (Int × List Int) :=
  (t.kind, t.idx, t.cert.map CRow.toPair)

end PolygonLines.FL
