import PolygonLines.Table107Data

/-!
# Relations stable under complex conjugation: data

Data for `PolygonLines.Conj`, with the computations that the kernel checks (`decide +kernel`).
Exponents are with respect to a primitive 4620th root of unity `η` (lists `SC62`) or its square
`ω = η ^ 2`, a primitive 2310th root (lists `PB4`, `L107`).
-/

namespace PolygonLines

/-- Exponents of the complex conjugates, with respect to a primitive `n`-th root. -/
def negL (n : Nat) (E : List Nat) : List Nat := E.map (fun e => (n - e) % n)

/-- Exponents with respect to a primitive 4620th root `η` of `η ^ k ω ^ e` (`ω = η ^ 2`), `e ∈ R`. -/
def rotL (k : Nat) (R : List Nat) : List Nat := R.map (fun e => (k + 2 * e) % 4620)

/-- The candidates for the exponent `k` of `u = η ^ k`, if `u ω ^ b` is the conjugate of `u ω ^ a`:
`u ^ 2 = ω ^ (-a-b)`, so `u = ± η ^ (-a-b)`. -/
def candK (a b s : Nat) : Nat := (4620 + s - a - b) % 4620

/-- The rotations of the relations `L` (exponents w.r.t. `ω`) that are stable under conjugation are in
`SC`. Only the rotations `u` with `u ω ^ a` and its conjugate in the relation are tried, `a` the first
exponent. -/
def scCheck (SC : List (List Nat)) (L : List (List Nat)) : Bool :=
  L.all (fun R => match R with
    | [] => true
    | a :: _ => R.all (fun b => [0, 2310].all (fun s =>
        let E := rotL (candK a b s) R
        !(negL 4620 E).isPerm E || SC.contains (isort E))))

/-- A rotation of a relation in `L` that shares an element with its conjugate equals its conjugate. -/
def overlapCheck (L : List (List Nat)) : Bool :=
  L.all (fun R => R.all (fun a => R.all (fun b => [0, 2310].all (fun s =>
    let E := rotL (candK a b s) R
    (negL 4620 E).isPerm E))))

/-- Two rotations `T`, `T'` of the relation `R` (of weight 6) such that `T` shares an element with its
conjugate, and the conjugate of `T` shares an element with `T'`: if `T + T'` is stable under
conjugation, then `T` or `T'` is the conjugate of `T`. -/
def overlap6Check (R : List Nat) : Bool :=
  R.all (fun a => R.all (fun b => [0, 2310].all (fun s =>
    let E := rotL (candK a b s) R
    (negL 4620 E).all (fun c => R.all (fun d =>
      let E' := rotL ((c + 4620 - 2 * d) % 4620) R
      !(negL 4620 (E ++ E')).isPerm (E ++ E') || (negL 4620 E).isPerm E ||
        (negL 4620 E).isPerm E')))))


/-- The relations of `L107` of weight at most 6: `R_2`, `R_3`, `R_5` and `(R_5 : R_3)`. -/
def PB4 : List (List Nat) :=
  [[0, 1155], [0, 770, 1540], [0, 462, 924, 1386, 1848], [0, 77, 539, 1001, 1463, 1540]]

/-- The 62 minimal relations of weight at most 12 that are stable under complex conjugation, with
exponents with respect to a primitive 4620th root of unity. -/
def SC62 : List (List Nat) :=
  [[0, 2310], [1155, 3465], [0, 1540, 3080], [770, 2310, 3850], [0, 924, 1848, 2772, 3696],
   [462, 1386, 2310, 3234, 4158], [462, 1386, 1540, 3080, 3234, 4158],
   [770, 924, 1848, 2772, 3696, 3850], [0, 154, 1694, 1848, 2772, 2926, 4466],
   [0, 660, 1320, 1980, 2640, 3300, 3960], [0, 924, 1078, 2002, 2618, 3542, 3696],
   [308, 1232, 1386, 2310, 3234, 3388, 4312], [330, 990, 1650, 2310, 2970, 3630, 4290],
   [462, 616, 2156, 2310, 2464, 4004, 4158], [154, 770, 1694, 1848, 2772, 2926, 3850, 4466],
   [308, 1232, 1386, 1540, 3080, 3234, 3388, 4312], [330, 990, 1540, 1650, 2970, 3080, 3630, 4290],
   [462, 616, 1540, 2156, 2464, 3080, 4004, 4158], [660, 770, 1320, 1980, 2640, 3300, 3850, 3960],
   [770, 924, 1078, 2002, 2618, 3542, 3696, 3850],
   [0, 110, 1320, 1430, 1980, 2640, 3190, 3300, 4510],
   [0, 154, 1078, 1694, 2002, 2618, 2926, 3542, 4466],
   [0, 550, 660, 1980, 2090, 2530, 2640, 3960, 4070],
   [0, 660, 1210, 1320, 1870, 2750, 3300, 3410, 3960],
   [220, 330, 1650, 1760, 2310, 2860, 2970, 4290, 4400],
   [308, 616, 1232, 2156, 2310, 2464, 3388, 4004, 4312],
   [330, 880, 990, 2200, 2310, 2420, 3630, 3740, 4290],
   [440, 990, 1100, 1650, 2310, 2970, 3520, 3630, 4180],
   [110, 770, 1320, 1430, 1980, 2640, 3190, 3300, 3850, 4510],
   [220, 330, 1540, 1650, 1760, 2860, 2970, 3080, 4290, 4400],
   [330, 880, 990, 1540, 2200, 2420, 3080, 3630, 3740, 4290],
   [330, 924, 990, 1650, 1848, 2772, 2970, 3630, 3696, 4290],
   [440, 990, 1100, 1540, 1650, 2970, 3080, 3520, 3630, 4180],
   [462, 660, 1320, 1386, 1980, 2640, 3234, 3300, 3960, 4158],
   [550, 660, 770, 1980, 2090, 2530, 2640, 3850, 3960, 4070],
   [660, 770, 1210, 1320, 1870, 2750, 3300, 3410, 3850, 3960],
   [0, 110, 550, 1430, 1980, 2090, 2530, 2640, 3190, 4070, 4510],
   [0, 110, 1210, 1320, 1430, 1870, 2750, 3190, 3300, 3410, 4510],
   [0, 420, 840, 1260, 1680, 2100, 2520, 2940, 3360, 3780, 4200],
   [0, 550, 660, 1210, 1870, 2090, 2530, 2750, 3410, 3960, 4070],
   [210, 630, 1050, 1470, 1890, 2310, 2730, 3150, 3570, 3990, 4410],
   [220, 330, 880, 1760, 2200, 2310, 2420, 2860, 3740, 4290, 4400],
   [220, 440, 1100, 1650, 1760, 2310, 2860, 2970, 3520, 4180, 4400],
   [440, 880, 990, 1100, 2200, 2310, 2420, 3520, 3630, 3740, 4180],
   [110, 462, 1320, 1386, 1430, 1980, 2640, 3190, 3234, 3300, 4158, 4510],
   [110, 550, 770, 1430, 1980, 2090, 2530, 2640, 3190, 3850, 4070, 4510],
   [110, 770, 1210, 1320, 1430, 1870, 2750, 3190, 3300, 3410, 3850, 4510],
   [154, 330, 990, 1650, 1694, 1848, 2772, 2926, 2970, 3630, 4290, 4466],
   [210, 630, 1050, 1470, 1540, 1890, 2730, 3080, 3150, 3570, 3990, 4410],
   [220, 330, 880, 1540, 1760, 2200, 2420, 2860, 3080, 3740, 4290, 4400],
   [220, 330, 924, 1650, 1760, 1848, 2772, 2860, 2970, 3696, 4290, 4400],
   [220, 440, 1100, 1540, 1650, 1760, 2860, 2970, 3080, 3520, 4180, 4400],
   [308, 660, 1232, 1320, 1386, 1980, 2640, 3234, 3300, 3388, 3960, 4312],
   [330, 880, 924, 990, 1848, 2200, 2420, 2772, 3630, 3696, 3740, 4290],
   [330, 924, 990, 1078, 1650, 2002, 2618, 2970, 3542, 3630, 3696, 4290],
   [420, 770, 840, 1260, 1680, 2100, 2520, 2940, 3360, 3780, 3850, 4200],
   [440, 880, 990, 1100, 1540, 2200, 2420, 3080, 3520, 3630, 3740, 4180],
   [440, 924, 990, 1100, 1650, 1848, 2772, 2970, 3520, 3630, 3696, 4180],
   [462, 550, 660, 1386, 1980, 2090, 2530, 2640, 3234, 3960, 4070, 4158],
   [462, 616, 660, 1320, 1980, 2156, 2464, 2640, 3300, 3960, 4004, 4158],
   [462, 660, 1210, 1320, 1386, 1870, 2750, 3234, 3300, 3410, 3960, 4158],
   [550, 660, 770, 1210, 1870, 2090, 2530, 2750, 3410, 3850, 3960, 4070]]

theorem PB4_ok : L107.all (fun R => !decide (R.length ≤ 6) || PB4.contains R) = true := by
  decide +kernel
theorem sc_ok : scCheck SC62 L107 = true := by decide +kernel
theorem overlap_ok : overlapCheck (PB4.take 3) = true := by decide +kernel
theorem overlap6_ok : overlap6Check [0, 77, 539, 1001, 1463, 1540] = true := by decide +kernel

end PolygonLines
