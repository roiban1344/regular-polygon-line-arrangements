import PolygonLines.Search3Defs
import PolygonLines.Lists

/-!
# Slot certificates for the kept leaves: definitions

A kept leaf `P` of a family `(K, J)` gets a certificate
`[e0_0, s0_0, e0_1, s0_1, e0_2, s0_2, slot_0, …, slot_5]`: a reference slot `e0_b` and sign `s0_b`
for each block, and a slot for each position (a constant `k`, or an offset `e` of its block). The
check `convCheck` says that the value of each position is the value of its slot, and that the slots
are exactly the constants and offsets of the family (as multisets, by sorting codes). The meaning
is in `PolygonLines.Search3Conv`. This file imports nothing from Mathlib.
-/

namespace PolygonLines.S3

/-- The check of one position. -/
def posOK (J : List Nat) (P : Nat) (c : List Nat) (r : Nat) : Bool :=
  let v := pos P r
  let sl := c.getD (6 + r) 0
  bif Nat.beq (Nat.mod v 4) 1 then
    Nat.ble sl 2310 && Nat.ble (Nat.add 102310 (Nat.mul 2 sl)) (Nat.add (Nat.div v 4) 184800) &&
    (Nat.beq (Nat.mod (Nat.sub (Nat.add (Nat.div v 4) 184800) (Nat.add 102310 (Nat.mul 2 sl))) 9240) 0 ||
     Nat.beq (Nat.mod (Nat.sub (Nat.add (Nat.add (Nat.div v 4) 184800) (Nat.mul 2 sl)) 102310) 9240) 0)
  else bif Nat.beq (Nat.mod v 4) 2 then
    let b := pb v
    let e0 := c.getD (Nat.mul 2 b) 0
    let s0 := c.getD (Nat.add (Nat.mul 2 b) 1) 0
    let sr : Int := bif Nat.beq (ps v) 0 then 1 else -1
    let sg : Int := bif Nat.beq s0 0 then sr else -sr
    Nat.blt b J.length && Nat.blt (ps v) 2 && Nat.blt s0 2 && Nat.ble sl 1848 && Nat.ble e0 1848 &&
    decide (((pc v : Int) - 100000 - 2310 + 2310 * sr - 4 * sg * ((sl : Int) - e0)) % 9240 = 0)
  else false

/-- The code of the slot of a position. -/
def slotCode (P : Nat) (c : List Nat) (r : Nat) : Nat :=
  bif Nat.beq (Nat.mod (pos P r) 4) 1 then c.getD (6 + r) 0
  else Nat.add (Nat.mul 10000 (Nat.add (pb (pos P r)) 1)) (c.getD (6 + r) 0)

/-- The codes of the constants and offsets of the family. -/
def canon (K J : List Nat) : List Nat :=
  K ++ (range' J.length).flatMap (fun b =>
    (getL PBl (getN 0 J b)).map (fun e => Nat.add (Nat.mul 10000 (Nat.add b 1)) e))

def convCheck (K J : List Nat) (P : Nat) (c : List Nat) : Bool :=
  Nat.beq c.length 12 && posOK J P c 0 && posOK J P c 1 && posOK J P c 2 && posOK J P c 3 &&
    posOK J P c 4 && posOK J P c 5 &&
    isort ([0, 1, 2, 3, 4, 5].map (slotCode P c)) == isort (canon K J)

def convAll (K J : List Nat) : List Nat → List (List Nat) → Bool
  | [], [] => true
  | P :: Ps, c :: cs => convCheck K J P c && convAll K J Ps cs
  | _, _ => false

/-- `p` holds for every element of the list (a core-only version of `List.Forall`). -/
def ForallL {α : Type} (p : α → Prop) : List α → Prop
  | [] => True
  | a :: l => p a ∧ ForallL p l

end PolygonLines.S3
