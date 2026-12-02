/-!
# The search for the pieces of three lines: definitions

Computations evaluated by the kernel in `Search3Data`; their meaning is in `PolygonLines.Search3`.
This file imports nothing, so that the kernel checks do not load Mathlib. The definitions use the
primitive operations `Nat.add`, `Nat.blt`, … and `bif`, which the kernel evaluates directly.

For a nested triple of lines, the six numbers `x_r = m_r / n` (Section 2) satisfy `sin(π x_r) =` the
values of a family (`concurrent_iff_family`). Each value fixes `x_r` up to sign and `2ℤ`
(a constant `k` of the family: `x = 1/2 ± k/2310 + 2m`), or relates `x_r` to the first position
`r₀` of the same parameter block. The search assigns the positions in the order `0, 3, 1, 2, 4, 5`
and prunes with interval bounds for the linear forms that are positive on the open simplex.

Values are scaled, `X = 4620 x`, and stored with an excess `OFF = 100000`.

* A position is a natural number: `0` unassigned; `1 + 4 Y` a constant with excess value `Y`;
  `2 + 4 (c + 2^18 (b + 4 s))` the value `X = c + (-1)^s T_b` (`c` with excess) for the parameter
  `T_b` (excess value of the first position of block `b`).
* The six positions are packed in base `2^24` (`P`); the open boxes `(lo, hi)` (excess) of the three
  parameters in base `2^18` (`B`).
-/

namespace PolygonLines.S3

def OFF : Nat := 100000
def W : Nat := 16777216
def V : Nat := 262144

def LOe (r : Nat) : Nat :=
  bif Nat.beq r 0 then 90760 else bif Nat.beq r 1 then 100000 else bif Nat.beq r 2 then 90760
  else 95380
def HIe (r : Nat) : Nat :=
  bif Nat.beq r 0 then 100000 else bif Nat.beq r 1 then 109240 else bif Nat.beq r 2 then 104620
  else bif Nat.beq r 3 then 109240 else 104620

/-- The code of position `r`. -/
def pos (P r : Nat) : Nat := Nat.mod (Nat.div P (Nat.pow W r)) W

/-- Lower and upper box bound of block `b`. -/
def blo (B b : Nat) : Nat := Nat.mod (Nat.div B (Nat.pow V (Nat.mul 2 b))) V
def bhi (B b : Nat) : Nat := Nat.mod (Nat.div B (Nat.pow V (Nat.add (Nat.mul 2 b) 1))) V

/-- For a block position: `c` (excess), block, sign bit. -/
def pc (v : Nat) : Nat := Nat.mod (Nat.div v 4) V
def pb (v : Nat) : Nat := Nat.mod (Nat.div (Nat.div v 4) V) 4
def ps (v : Nat) : Nat := Nat.div (Nat.div (Nat.div v 4) V) 4

/-- Closed bounds of position `r` (excess). -/
def lo (P B r : Nat) : Nat :=
  let v := pos P r
  bif Nat.beq v 0 then LOe r
  else bif Nat.beq (Nat.mod v 4) 1 then Nat.div v 4
  else bif Nat.beq (ps v) 0 then Nat.sub (Nat.add (pc v) (blo B (pb v))) OFF
  else Nat.sub (Nat.add (pc v) OFF) (bhi B (pb v))

def hi (P B r : Nat) : Nat :=
  let v := pos P r
  bif Nat.beq v 0 then HIe r
  else bif Nat.beq (Nat.mod v 4) 1 then Nat.div v 4
  else bif Nat.beq (ps v) 0 then Nat.sub (Nat.add (pc v) (bhi B (pb v))) OFF
  else Nat.sub (Nat.add (pc v) OFF) (blo B (pb v))

def add3 (a b c : Nat) : Nat := Nat.add (Nat.add a b) c
def add4 (a b c d : Nat) : Nat := Nat.add (Nat.add a b) (Nat.add c d)
def add6 (a b c d e f : Nat) : Nat := Nat.add (add3 a b c) (add3 d e f)

/-- The six forms positive on the open simplex, and the sum, tested on the bounds. -/
def feas (P B : Nat) : Bool :=
  let l0 := lo P B 0; let l1 := lo P B 1; let l2 := lo P B 2
  let l3 := lo P B 3; let l4 := lo P B 4; let l5 := lo P B 5
  let h0 := hi P B 0; let h1 := hi P B 1; let h2 := hi P B 2
  let h3 := hi P B 3; let h4 := hi P B 4; let h5 := hi P B 5
  Nat.blt (Nat.mul 2 (Nat.add l0 l3)) 400000 && Nat.blt 400000 (Nat.mul 2 (Nat.add h1 h2)) &&
  Nat.blt l4 h5 &&
  Nat.blt (add3 l2 l5 400000) (Nat.add (add4 h0 h1 h3 h4) 200000) &&
  Nat.blt (Nat.add (add4 l0 l1 l2 l5) 200000) (add3 h3 h4 400000) &&
  Nat.blt (Nat.add (Nat.mul 2 l1) 200000) (Nat.add (Nat.mul 2 h0) 218480) &&
  Nat.ble (add6 l0 l1 l2 l3 l4 l5) 600000 && Nat.ble 600000 (add6 h0 h1 h2 h3 h4 h5)

/-! ### Tightening the box of a parameter

For a form and block `b`, the positive side is `Lp + α T_b` and the negative side `Ln + β T_b`. A
position with positive coefficient `k` contributes (`kind` `0` not in `b`, `1` `X = c + T`, `2`
`X = c - T`): `0`: `Lp += k hi`; `1`: `Lp += k c`, `Ln += k OFF`, `α += k`; `2`: `Lp += k (c + OFF)`,
`β += k`. With negative coefficient `-k`: `0`: `Ln += k lo`; `1`: `Ln += k c`, `Lp += k OFF`,
`β += k`; `2`: `Ln += k (c + OFF)`, `α += k`. The four sums are packed in one number, base `2^40`. -/

def Z : Nat := 1099511627776

def kind (P b r : Nat) : Nat :=
  let v := pos P r
  bif Nat.beq (Nat.mod v 4) 2 && Nat.beq (pb v) b then (bif Nat.beq (ps v) 0 then 1 else 2) else 0

/-- Packed contribution `Lp + Z Ln + Z² α + Z³ β` of a position with positive coefficient `k`. -/
def cp (P B b r k : Nat) : Nat :=
  let t := kind P b r
  bif Nat.beq t 0 then Nat.mul k (hi P B r)
  else bif Nat.beq t 1 then
    Nat.add (Nat.mul k (pc (pos P r))) (Nat.add (Nat.mul (Nat.mul k OFF) Z) (Nat.mul k (Nat.mul Z Z)))
  else Nat.add (Nat.mul k (Nat.add (pc (pos P r)) OFF)) (Nat.mul k (Nat.mul Z (Nat.mul Z Z)))

/-- The same for a position with negative coefficient `-k`. -/
def cn (P B b r k : Nat) : Nat :=
  let t := kind P b r
  bif Nat.beq t 0 then Nat.mul (Nat.mul k (lo P B r)) Z
  else bif Nat.beq t 1 then
    Nat.add (Nat.mul (Nat.mul k (pc (pos P r))) Z)
      (Nat.add (Nat.mul k OFF) (Nat.mul k (Nat.mul Z (Nat.mul Z Z))))
  else Nat.add (Nat.mul (Nat.mul k (Nat.add (pc (pos P r)) OFF)) Z) (Nat.mul k (Nat.mul Z Z))

/-- Tighten with the packed sums `Q` (plus constants `kp`, `kn`); `0` is the empty box, the box code
is stored with `+1`. -/
def tight1 (B b Q kp kn : Nat) : Nat :=
  bif Nat.beq B 0 then 0 else
  let Lp := Nat.add (Nat.mod Q Z) kp
  let Ln := Nat.add (Nat.mod (Nat.div Q Z) Z) kn
  let al := Nat.mod (Nat.div Q (Nat.mul Z Z)) Z
  let be := Nat.div Q (Nat.mul Z (Nat.mul Z Z))
  let l := blo (Nat.sub B 1) b
  let h := bhi (Nat.sub B 1) b
  bif Nat.beq al be then (bif Nat.blt Ln Lp then B else 0)
  else bif Nat.blt be al then
    (bif Nat.ble Lp Ln then
      let l' := Nat.max l (Nat.div (Nat.sub Ln Lp) (Nat.sub al be))
      bif Nat.blt l' h then Nat.add B (Nat.mul (Nat.sub l' l) (Nat.pow V (Nat.mul 2 b))) else 0
    else B)
  else
    (bif Nat.blt Ln Lp then
      let d := Nat.sub be al
      let h' := Nat.min h (Nat.div (Nat.sub (Nat.add (Nat.sub Lp Ln) d) 1) d)
      bif Nat.blt l h' then Nat.sub B (Nat.mul (Nat.sub h h') (Nat.pow V (Nat.add (Nat.mul 2 b) 1)))
      else 0
    else 0)

def tightB (P b B : Nat) : Nat :=
  let B0 := tight1 B b (Nat.add (cn P (Nat.sub B 1) b 0 2) (cn P (Nat.sub B 1) b 3 2)) 400000 0
  let B1 := tight1 B0 b (Nat.add (cp P (Nat.sub B0 1) b 1 2) (cp P (Nat.sub B0 1) b 2 2)) 0 400000
  let B2 := tight1 B1 b (Nat.add (cp P (Nat.sub B1 1) b 5 2) (cn P (Nat.sub B1 1) b 4 2)) 200000 200000
  let B3 := tight1 B2 b (Nat.add (add4 (cp P (Nat.sub B2 1) b 0 1) (cp P (Nat.sub B2 1) b 1 1)
      (cp P (Nat.sub B2 1) b 3 1) (cp P (Nat.sub B2 1) b 4 1))
      (Nat.add (cn P (Nat.sub B2 1) b 2 1) (cn P (Nat.sub B2 1) b 5 1))) 200000 400000
  let B4 := tight1 B3 b (Nat.add (Nat.add (cp P (Nat.sub B3 1) b 3 1) (cp P (Nat.sub B3 1) b 4 1))
      (add4 (cn P (Nat.sub B3 1) b 0 1) (cn P (Nat.sub B3 1) b 1 1) (cn P (Nat.sub B3 1) b 2 1)
        (cn P (Nat.sub B3 1) b 5 1))) 400000 200000
  tight1 B4 b (Nat.add (cp P (Nat.sub B4 1) b 0 2) (cn P (Nat.sub B4 1) b 1 2)) 218480 200000

/-- Tighten the opened blocks (`ob` a bit mask), then test; `0` if pruned, else the boxes `+1`. -/
def tighten (P B ob : Nat) : Nat :=
  let B1 := bif Nat.beq (Nat.mod ob 2) 1 then tightB P 0 (Nat.add B 1) else Nat.add B 1
  let B2 := bif Nat.beq (Nat.mod (Nat.div ob 2) 2) 1 then tightB P 1 B1 else B1
  let B3 := bif Nat.beq (Nat.mod (Nat.div ob 4) 2) 1 then tightB P 2 B2 else B2
  bif Nat.beq B3 0 then 0 else bif feas P (Nat.sub B3 1) then B3 else 0

/-! ### The children of a state -/

def memN (a : Nat) : List Nat → Bool
  | [] => false
  | b :: l => Nat.beq a b || memN a l
def dedupN : List Nat → List Nat
  | [] => []
  | a :: l => bif memN a l then dedupN l else a :: dedupN l
def eraseN (a : Nat) : List Nat → List Nat
  | [] => []
  | b :: l => bif Nat.beq a b then l else b :: eraseN a l
def getN (d : Nat) : List Nat → Nat → Nat
  | [], _ => d
  | a :: _, 0 => a
  | _ :: l, i + 1 => getN d l i
def setN (x : Nat) : List Nat → Nat → List Nat
  | [], _ => []
  | _ :: l, 0 => x :: l
  | a :: l, i + 1 => a :: setN x l i
def getL : List (List Nat) → Nat → List Nat
  | [], _ => []
  | a :: _, 0 => a
  | _ :: l, i + 1 => getL l i
def setL (x : List Nat) : List (List Nat) → Nat → List (List Nat)
  | [], _ => []
  | _ :: l, 0 => x :: l
  | a :: l, i + 1 => a :: setL x l i

/-- Candidate excess values of a constant `k` at position `r`: `X = 2310 ± 2k + 9240 m`. -/
def candK (r k : Nat) : List Nat :=
  let a := Nat.add 102310 (Nat.mul 2 k)
  let b := Nat.sub 102310 (Nat.mul 2 k)
  let c := fun x => bif Nat.blt (LOe r) x && Nat.blt x (HIe r) then [x] else []
  dedupN (c (Nat.sub a 18480) ++ c (Nat.sub a 9240) ++ c a ++ c (Nat.add a 9240) ++
    c (Nat.add a 18480) ++ c (Nat.sub b 18480) ++ c (Nat.sub b 9240) ++ c b ++ c (Nat.add b 9240) ++
    c (Nat.add b 18480))

/-- `c + OFF` for `X = c + s T`: slot `e`, first slot `e0`, sign bits `s1`, `s = s1 s0`, lift
`m - 3`: `c = 2310 - 2310 s + 4 s1 (e - e0) + 9240 (m - 3)`. -/
def blockC (e e0 s1 s m : Nat) : Nat :=
  Nat.sub (Nat.sub (Nat.add (Nat.add (bif Nat.beq s 1 then 104620 else OFF) (Nat.mul 9240 m))
    (bif Nat.beq s1 1 then Nat.mul 4 e0 else Nat.mul 4 e))
    (bif Nat.beq s1 1 then Nat.mul 4 e else Nat.mul 4 e0)) 27720

/-- Offsets of the four parameter blocks `R_2, R_3, R_5, (R_5 : R_3)`. -/
def PBl : List (List Nat) :=
  [[0, 1155], [0, 770, 1540], [0, 462, 924, 1386, 1848], [0, 77, 539, 1001, 1463, 1540]]

/-- A search state: positions `P`, boxes `B`, remaining constants, remaining offsets per block, and
for each block `0` (closed) or `1 + 2 e0 + s0` (opened with first slot `e0`, sign bit `s0`). -/
structure St where
  P : Nat
  B : Nat
  remC : List Nat
  rb : List (List Nat)
  opn : List Nat
  deriving DecidableEq

def omask : List Nat → Nat
  | [] => 0
  | o :: l => Nat.add (bif Nat.beq o 0 then 0 else 1) (Nat.mul 2 (omask l))

def range' : Nat → List Nat
  | 0 => []
  | n + 1 => range' n ++ [n]

def flatMapN {α : Type} (f : Nat → List α) : List Nat → List α
  | [] => []
  | a :: l => f a ++ flatMapN f l

def filterMapN {α : Type} (f : Nat → Option α) : List Nat → List α
  | [] => []
  | a :: l => match f a with
    | some x => x :: filterMapN f l
    | none => filterMapN f l

/-- Children from the constants. -/
def kidsK (st : St) (r : Nat) : List St :=
  flatMapN (fun k => filterMapN (fun X =>
    let P' := Nat.add st.P (Nat.mul (Nat.add 1 (Nat.mul 4 X)) (Nat.pow W r))
    let B' := tighten P' st.B (omask st.opn)
    bif Nat.beq B' 0 then none else some ⟨P', Nat.sub B' 1, eraseN k st.remC, st.rb, st.opn⟩)
    (candK r k)) (dedupN st.remC)

/-- Children from opening block `b`. -/
def kidsOpen (J : List Nat) (st : St) (r b : Nat) : List St :=
  let rem := getL st.rb b
  let group := !Nat.beq (getN 0 J b) 3
  flatMapN (fun e0 => filterMapN (fun s0 =>
    let P' := Nat.add st.P
      (Nat.mul (Nat.add 2 (Nat.mul 4 (Nat.add OFF (Nat.mul V b)))) (Nat.pow W r))
    let l := blo st.B b
    let h := bhi st.B b
    let B0 := Nat.add (Nat.add (Nat.sub st.B (Nat.add (Nat.mul l (Nat.pow V (Nat.mul 2 b)))
      (Nat.mul h (Nat.pow V (Nat.add (Nat.mul 2 b) 1)))))
      (Nat.mul (LOe r) (Nat.pow V (Nat.mul 2 b)))) (Nat.mul (HIe r) (Nat.pow V (Nat.add (Nat.mul 2 b) 1)))
    let opn' := setN (Nat.add 1 (Nat.add (Nat.mul 2 e0) s0)) st.opn b
    let B' := tighten P' B0 (omask opn')
    bif Nat.beq B' 0 then none
    else some ⟨P', Nat.sub B' 1, st.remC, setL (eraseN e0 rem) st.rb b, opn'⟩)
    (bif group then [0] else [0, 1])) (bif group then [0] else dedupN rem)

/-- Children from an opened block `b` with first slot `e0` and sign bit `s0`. -/
def kidsBlock (st : St) (r b e0 s0 : Nat) : List St :=
  let rem := getL st.rb b
  flatMapN (fun e => flatMapN (fun s1 =>
    let s := bif Nat.beq s0 s1 then 0 else 1
    filterMapN (fun m =>
      let c := blockC e e0 s1 s m
      let tl := bif Nat.beq s 1 then Nat.sub (Nat.add c OFF) (HIe r) else Nat.sub (Nat.add (LOe r) OFF) c
      let th := bif Nat.beq s 1 then Nat.sub (Nat.add c OFF) (LOe r) else Nat.sub (Nat.add (HIe r) OFF) c
      let l0 := blo st.B b
      let h0 := bhi st.B b
      let l := Nat.max l0 tl
      let h := Nat.min h0 th
      bif Nat.blt l h then
        let P' := Nat.add st.P (Nat.mul (Nat.add 2 (Nat.mul 4 (Nat.add c
          (Nat.mul V (Nat.add b (Nat.mul 4 s)))))) (Nat.pow W r))
        let B0 := Nat.sub (Nat.add st.B (Nat.mul (Nat.sub l l0) (Nat.pow V (Nat.mul 2 b))))
          (Nat.mul (Nat.sub h0 h) (Nat.pow V (Nat.add (Nat.mul 2 b) 1)))
        let B' := tighten P' B0 (omask st.opn)
        bif Nat.beq B' 0 then none
        else some ⟨P', Nat.sub B' 1, st.remC, setL (eraseN e rem) st.rb b, st.opn⟩
      else none) [0, 1, 2, 3, 4, 5, 6]) [0, 1]) (dedupN rem)

def children (J : List Nat) (st : St) (r : Nat) : List St :=
  kidsK st r ++ flatMapN (fun b =>
    let o := getN 0 st.opn b
    bif Nat.beq o 0 then kidsOpen J st r b
    else kidsBlock st r b (Nat.div (Nat.sub o 1) 2) (Nat.mod (Nat.sub o 1) 2)) (range' st.rb.length)

def sumL : List Nat → Nat
  | [] => 0
  | a :: l => Nat.add a (sumL l)

/-- Number of leaves of the search. -/
def count (J : List Nat) : List Nat → St → Nat
  | [], _ => 1
  | r :: rs, st => sumL ((children J st r).map (fun st' => count J rs st'))

/-- The order of the positions. -/
def order : List Nat := [0, 3, 1, 2, 4, 5]

/-- The initial state of a family `(K, J)`; unopened boxes are `(0, 1)`. -/
def init (K J : List Nat) : St :=
  ⟨0, (range' J.length).foldl (fun acc b => Nat.add acc (Nat.pow V (Nat.add (Nat.mul 2 b) 1))) 0,
    K, J.map (fun j => getL PBl j), List.replicate J.length 0⟩

/-! ### Leaves

At a leaf every position is `X_r = c_r + s_r T_{b_r}` (`s_r = 0` for a constant). A leaf is either kept
(a candidate piece) or shown empty by a Farkas certificate: multipliers `λ_1, …, λ_6 ≥ 0` for the six
forms and `μ` (as `μ⁺ - μ⁻`) for the sum, such that `∑ λ_i f_i + μ ∑ X_r` has no `T` terms and a
constant `K` with `K ≤ 0` (if some `λ_i > 0`) or `K ≠ 0` (if all `λ_i = 0`). -/

/-- Coefficients of the six forms, and their constants. -/
def fcoef : List (List Int) :=
  [[-2, 0, 0, -2, 0, 0], [0, 2, 2, 0, 0, 0], [0, 0, 0, 0, -2, 2],
   [1, 1, -1, 1, 1, -1], [-1, -1, -1, 1, 1, -1], [2, -2, 0, 0, 0, 0]]
def fconst : List Int := [0, 0, 0, 0, 0, 18480]

/-- `c_r` (as an integer, without excess), block, and sign `s_r ∈ {-1, 0, 1}`. -/
def leafC (P r : Nat) : Int :=
  let v := pos P r
  bif Nat.beq (Nat.mod v 4) 1 then (Nat.div v 4 : Int) - 100000 else (pc v : Int) - 100000
def leafS (P r : Nat) : Int :=
  let v := pos P r
  bif Nat.beq (Nat.mod v 4) 1 then 0 else bif Nat.beq (ps v) 0 then 1 else -1
def leafB (P r : Nat) : Nat := pb (pos P r)

def dotL : List Int → List Int → Int
  | a :: l, b :: m => a * b + dotL l m
  | _, _ => 0

/-- Check a Farkas certificate `[λ_1, …, λ_6, μ⁺, μ⁻]` for the leaf `P`. -/
def farkas (P : Nat) (cert : List Nat) : Bool :=
  let lam : List Int := (cert.take 6).map (fun (x : Nat) => Int.ofNat x)
  let mu : Int := Int.ofNat (cert.getD 6 0) - Int.ofNat (cert.getD 7 0)
  let w : List Int := [0, 1, 2, 3, 4, 5].map (fun r => dotL lam (fcoef.map (fun row => row.getD r 0)) + mu)
  let tb : Nat → Int := fun b => dotL w ([0, 1, 2, 3, 4, 5].map (fun r =>
    bif Nat.beq (leafB P r) b then leafS P r else 0))
  let K := dotL w ([0, 1, 2, 3, 4, 5].map (leafC P)) + dotL lam fconst
  let sl := lam.foldl (· + ·) 0
  cert.length == 8 && decide (tb 0 = 0) && decide (tb 1 = 0) && decide (tb 2 = 0) &&
    (decide (0 < sl) && decide (K ≤ 0) || decide (sl = 0) && decide (K ≠ 0))

/-- Run the search, consuming one certificate per leaf: `[]` keeps the leaf, otherwise a Farkas
certificate. Returns the remaining certificates and the kept leaves (in reverse order), or `none`. -/
def run (J : List Nat) : List Nat → St → List (List Nat) × List Nat → Option (List (List Nat) × List Nat)
  | [], st, (c :: cs, kept) =>
    bif c.isEmpty then some (cs, st.P :: kept) else bif farkas st.P c then some (cs, kept) else none
  | [], _, ([], _) => none
  | r :: rs, st, acc => (children J st r).foldl (fun o st' => match o with
      | none => none
      | some a => run J rs st' a) (some acc)

/-- The leaves of the search (for producing the certificates). -/
def leaves (J : List Nat) : List Nat → St → List Nat
  | [], st => [st.P]
  | r :: rs, st => (children J st r).flatMap (fun st' => leaves J rs st')

/-- Number of nodes of the search below a state (for splitting the kernel checks). -/
def nodes (J : List Nat) : List Nat → St → Nat
  | [], _ => 1
  | r :: rs, st => Nat.add 1 (sumL ((children J st r).map (fun st' => nodes J rs st')))

/-- Check the certificates of a list of leaves; return the kept leaves. -/
def checkLeaves : List Nat → List (List Nat) → Option (List Nat)
  | [], [] => some []
  | P :: Ps, c :: cs => match checkLeaves Ps cs with
    | none => none
    | some k => bif c.isEmpty then some (P :: k) else bif farkas P c then some k else none
  | _, _ => none

end PolygonLines.S3
