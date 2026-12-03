import PolygonLines.LJ
import PolygonLines.L2Data
import PolygonLines.UnionQP

/-!
# The closed formulas of the exterior counts

`Lvals n = [L₂(n), …, L₇(n)]` from the closed formulas, and the formulas of Paper I as
`tgt cs n = n (c₀ n³ + c₁ n² + c₂ n + c₃ + c₄ n δ₆ + Σᵢ c_{5+i} δ_{mᵢ})`. An identity `Ident` says
`scale · n · Σ_j aⱼ L_j(n) = tgt cs n`: for the exterior count `24 X` (`identX`) and the `k`-fold
counts `48 x_k` (`identK k`). The kernel checks them on five points of each even residue class
modulo `2520` (`classOK`).
-/

namespace PolygonLines.FL

open PolygonLines S3

/-- `1` if `m ∣ n`, else `0`. -/
def dZ (m n : ℕ) : ℤ := if n % m = 0 then 1 else 0

/-- The moduli of the formulas. -/
def mList : List ℕ := [4, 6, 12, 18, 24, 30, 42, 60, 84, 90, 120, 210]

/-- `n (c₀ n³ + c₁ n² + c₂ n + c₃ + c₄ n δ₆ + Σᵢ c_{5+i} δ_{mᵢ})`. -/
def tgt (cs : List ℤ) (n : ℕ) : ℤ :=
  (n : ℤ) * (cs.getD 0 0 * (n : ℤ) ^ 3 + cs.getD 1 0 * (n : ℤ) ^ 2 + cs.getD 2 0 * n + cs.getD 3 0 +
    cs.getD 4 0 * n * dZ 6 n + ((List.range 12).map (fun i => cs.getD (5 + i) 0 * dZ (mList.getD i 1) n)).sum)

/-- `[L₂(n), …, L₇(n)]` by the closed formulas. -/
def Lvals (n : ℕ) : List ℤ :=
  [(((n - 1).choose 3 : ℕ) : ℤ) - cntFn 3 F2 n, unionFn U3u U3es U3is n, unionFn U4u U4es U4is n,
    unionFn U5u U5es U5is n, unionFn U6u U6es U6is n, unionFn U7u U7es U7is n]

/-- `Σᵢ aᵢ Lᵢ`. -/
def comb (as L : List ℤ) : ℤ := ((List.range 6).map (fun i => as.getD i 0 * L.getD i 0)).sum

/-- An identity `scale · n · Σ_j aⱼ L_j(n) = tgt cs n`. -/
structure Ident where
  as : List ℤ
  scale : ℤ
  cs : List ℤ

/-- `24 X(n) = 12 n Σ_j (-1)^j (j - 1) L_j`. -/
def identX : Ident :=
  ⟨[1, -2, 3, -4, 5, -6], 12,
    [2, -24, 130, -180, -300, -84, 1704, 1776, 2592, 1632, -960, -2496, -13104, -5760, -3456, -5760, -3456]⟩

/-- `48 x_k(n) = 24 n Σ_j (-1)^{j-k} C(j, k) L_j`. -/
def identK : ℕ → Ident
  | 2 => ⟨[1, -3, 6, -10, 15, -21], 24,
      [4, -57, 356, -516, -792, -252, 4464, 4752, 7200, 4704, -672, -5568, -35136, -16704, -10368, -16704, -10368]⟩
  | 3 => ⟨[0, 1, -4, 10, -20, 35], 24,
      [0, 9, -96, 156, 136, 84, -720, -912, -1632, -1440, -1776, -192, 6528, 5184, 3456, 5184, 3456]⟩
  | 4 => ⟨[0, 0, 1, -5, 15, -35], 24, [0, 0, 0, 0, 44, 0, -264, -216, -384, 96, 192, 384, 2400, -288, 0, -288, 0]⟩
  | 5 => ⟨[0, 0, 0, 1, -6, 21], 24, [0, 0, 0, 0, 12, 0, -72, -72, 0, -96, 96, 384, 0, 288, 0, 288, 0]⟩
  | 6 => ⟨[0, 0, 0, 0, 1, -7], 24, [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 192, 0, -192, 0, 0, 0, 0]⟩
  | 7 => ⟨[0, 0, 0, 0, 0, 1], 24, [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 48, 0, 192, 0, 0, 0, 0]⟩
  | _ => ⟨[], 0, []⟩

/-- The identities checked. -/
def idents : List Ident := [identX, identK 2, identK 3, identK 4, identK 5, identK 6, identK 7]

/-- The identity holds at `n`. -/
def identAt (I : Ident) (L : List ℤ) (n : ℕ) : Bool := I.scale * n * comb I.as L == tgt I.cs n

/-- The identities on five points of the residue class of `ρ` modulo `2520`. -/
def classOK (ρ : ℕ) : Bool :=
  (List.range 5).all (fun t => let L := Lvals (2520 * t + ρ); idents.all (fun I => identAt I L (2520 * t + ρ)))

end PolygonLines.FL
