import Mathlib.Tactic
import Mathlib.Data.Rat.Floor

/-!
# Exact signed interval counts, Paper XV §8

The interval bounds are represented by integer numerators over a common
period P. All contributions are multiplied by twenty-four so that the plane
composition count is an integer polynomial as well. A residue certificate
checks the three coefficients after writing n = P*t+r. This establishes
the identity for every n, rather than evaluating finitely many values of n.
-/

namespace ElementaryCountCore

structure Pattern where
  dim : ℕ
  divisor : ℤ
  lower : ℤ
  upper : ℤ
  weight : ℤ
  deriving DecidableEq, Repr

structure Coefficient where
  divisor : ℤ
  constant : ℤ
  linear : ℤ
  quadratic : ℤ
  deriving DecidableEq, Repr

abbrev Poly := ℤ × ℤ × ℤ

def Poly.eval (p : Poly) (t : ℤ) : ℤ := p.1+p.2.1*t+p.2.2*t^2

def Poly.add (p q : Poly) : Poly :=
  (p.1+q.1,p.2.1+q.2.1,p.2.2+q.2.2)

theorem eval_add (p q : Poly) (t : ℤ) :
    (p.add q).eval t = p.eval t + q.eval t := by
  unfold Poly.add Poly.eval
  ring

def intervalValue (P n a b : ℤ) : ℤ := -((-n*b)/P) - (n*a/P) - 1

/-- The integer floor formula is exactly the rational open interval formula
of the manuscript. -/
theorem interval_value_eq (P : ℕ) (n a b : ℤ) :
    intervalValue P n a b = ⌈(↑(n*b) / (P:ℚ) : ℚ)⌉ -
      ⌊(↑(n*a) / (P:ℚ) : ℚ)⌋ - 1 := by
  rw [Rat.ceil_intCast_div_natCast,Rat.floor_intCast_div_natCast]
  unfold intervalValue
  ring_nf

theorem interval_periodic (P t r a b : ℤ) (hP : P ≠ 0) :
    intervalValue P (P*t+r) a b = intervalValue P r a b + (b-a)*t := by
  unfold intervalValue
  rw [show -(P*t+r)*b = (-r*b)+(-t*b)*P by ring,
      show (P*t+r)*a = r*a+(t*a)*P by ring,
      Int.add_mul_ediv_right _ _ hP,Int.add_mul_ediv_right _ _ hP]
  ring

theorem mod_periodic (P d t r : ℤ) (hd : d ∣ P) :
    (P*t+r)%d = r%d := by
  obtain ⟨u,hu⟩ := hd
  rw [hu,show d*u*t+r = r+(u*t)*d by ring,Int.add_mul_emod_self_right]

/-- A point contributes 24*w, a line 24*w times its open interval count, and a
plane w times 24*binomial(n/2-1,2) = 3*w*(n²-6n+8) on even n. -/
def patternValue (P : ℤ) (row : Pattern) (n : ℤ) : ℤ :=
  if n % row.divisor = 0 then
    row.weight * (match row.dim with
      | 0 => 24
      | 1 => 24*intervalValue P n row.lower row.upper
      | _ => 3*(n^2-6*n+8))
  else 0

def patternPoly (P : ℤ) (row : Pattern) (r : ℤ) : Poly :=
  if r % row.divisor = 0 then
    match row.dim with
    | 0 => (24*row.weight,0,0)
    | 1 => (24*row.weight*intervalValue P r row.lower row.upper,
             24*row.weight*(row.upper-row.lower),0)
    | _ => (3*row.weight*(r^2-6*r+8),3*row.weight*P*(2*r-6),3*row.weight*P^2)
  else (0,0,0)

theorem pattern_eval (P t r : ℤ) (row : Pattern) (hP : P ≠ 0)
    (hd : row.divisor ∣ P) :
    patternValue P row (P*t+r) = (patternPoly P row r).eval t := by
  unfold patternValue patternPoly
  rw [mod_periodic P row.divisor t r hd]
  split_ifs
  · cases hdim : row.dim with
    | zero => simp [Poly.eval]; ring
    | succ d =>
      cases d with
      | zero => rw [interval_periodic _ _ _ _ _ hP]; simp [Poly.eval]; ring
      | succ d => simp [Poly.eval]; ring
  · simp [Poly.eval]

def coefficientValue (row : Coefficient) (n : ℤ) : ℤ :=
  if n % row.divisor = 0 then row.constant+row.linear*n+row.quadratic*n^2 else 0

def coefficientPoly (P : ℤ) (row : Coefficient) (r : ℤ) : Poly :=
  if r % row.divisor = 0 then
    (row.constant+row.linear*r+row.quadratic*r^2,
     P*(row.linear+2*row.quadratic*r), P^2*row.quadratic)
  else (0,0,0)

theorem coefficient_eval (P t r : ℤ) (row : Coefficient) (hd : row.divisor ∣ P) :
    coefficientValue row (P*t+r) = (coefficientPoly P row r).eval t := by
  unfold coefficientValue coefficientPoly
  rw [mod_periodic P row.divisor t r hd]
  split_ifs <;> simp [Poly.eval]
  ring

def sumPolys (ps : List Poly) : Poly := ps.foldr Poly.add (0,0,0)

theorem sum_polys_eval (ps : List Poly) (t : ℤ) :
    (sumPolys ps).eval t = (ps.map (fun p => p.eval t)).sum := by
  induction ps with
  | nil => simp [sumPolys,Poly.eval]
  | cons a l ih =>
    change (a.add (sumPolys l)).eval t = a.eval t + (l.map (fun p => p.eval t)).sum
    rw [eval_add,ih]

def patternSum (P : ℤ) (rows : List Pattern) (n : ℤ) : ℤ :=
  (rows.map (fun row => patternValue P row n)).sum

def targetSum (rows : List Coefficient) (n : ℤ) : ℤ :=
  (rows.map (fun row => coefficientValue row n)).sum

theorem pattern_sum_eval (P t r : ℤ) (rows : List Pattern) (hP : P ≠ 0)
    (hd : ∀ row ∈ rows, row.divisor ∣ P) :
    patternSum P rows (P*t+r) =
      (sumPolys (rows.map (fun row => patternPoly P row r))).eval t := by
  rw [sum_polys_eval]
  unfold patternSum
  congr 1
  rw [List.map_map]
  exact List.map_congr_left (fun row hrow => pattern_eval P t r row hP (hd row hrow))

theorem target_sum_eval (P t r : ℤ) (rows : List Coefficient)
    (hd : ∀ row ∈ rows, row.divisor ∣ P) :
    targetSum rows (P*t+r) =
      (sumPolys (rows.map (fun row => coefficientPoly P row r))).eval t := by
  rw [sum_polys_eval]
  unfold targetSum
  congr 1
  rw [List.map_map]
  exact List.map_congr_left (fun row hrow => coefficient_eval P t r row (hd row hrow))

def checkResidue (P : ℕ) (evenOnly : Bool) (rows : List Pattern)
    (target : List Coefficient) (r : ℕ) : Bool :=
  if evenOnly && r%2 != 0 then true
  else sumPolys (rows.map (fun row => patternPoly P row r)) ==
    sumPolys (target.map (fun row => coefficientPoly P row r))

def checkCertificate (P : ℕ) (evenOnly : Bool) (rows : List Pattern)
    (target : List Coefficient) : Bool :=
  rows.all (fun row => decide (row.divisor ∣ (P:ℤ))) &&
    target.all (fun row => decide (row.divisor ∣ (P:ℤ))) &&
    (List.range P).all (checkResidue P evenOnly rows target)

/-- Bounded residue blocks keep the finite kernel checks small. -/
def checkBlock (P B : ℕ) (evenOnly : Bool) (rows : List Pattern)
    (target : List Coefficient) (k : ℕ) : Bool :=
  (List.range B).all fun r => checkResidue P evenOnly rows target (B*k+r)

theorem certificate_from_blocks {P B : ℕ} (hB : 0 < B) (hd : B ∣ P)
    (evenOnly : Bool) (rows : List Pattern) (target : List Coefficient)
    (hrows : rows.all (fun row => decide (row.divisor ∣ (P:ℤ))) = true)
    (htarget : target.all (fun row => decide (row.divisor ∣ (P:ℤ))) = true)
    (hblocks : ∀ k < P/B, checkBlock P B evenOnly rows target k = true) :
    checkCertificate P evenOnly rows target = true := by
  unfold checkCertificate
  simp only [hrows,htarget,Bool.true_and]
  apply List.all_eq_true.mpr
  intro r hr
  have hk : r/B < P/B := (Nat.div_lt_iff_lt_mul hB).mpr (by
    rw [Nat.div_mul_cancel hd]
    exact List.mem_range.mp hr)
  have hb := List.all_eq_true.mp (hblocks (r/B) hk) (r%B)
    (List.mem_range.mpr (Nat.mod_lt r hB))
  rwa [Nat.div_add_mod] at hb

theorem certificate_sound {P : ℕ} (hP : 0 < P) (heP : (2:ℤ) ∣ (P:ℤ))
    (evenOnly : Bool) (rows : List Pattern) (target : List Coefficient)
    (h : checkCertificate P evenOnly rows target = true)
    (n : ℤ) (heven : evenOnly = true → n%2=0) :
    patternSum P rows n = targetSum target n := by
  simp only [checkCertificate,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨hrows,htarget⟩,hcheck⟩ := h
  let r := n % (P:ℤ)
  let t := n / (P:ℤ)
  have hP' : (P:ℤ) ≠ 0 := by exact_mod_cast hP.ne'
  have hr0 : 0 ≤ r := Int.emod_nonneg _ hP'
  have hrP : r < P := Int.emod_lt_of_pos _ (by exact_mod_cast hP)
  have hn : n = P*t+r := by
    dsimp [r,t]
    rw [add_comm,Int.emod_add_mul_ediv]
  have hrnat : (r.toNat : ℤ) = r := Int.toNat_of_nonneg hr0
  have hrmem : r.toNat ∈ List.range P := by
    apply List.mem_range.mpr
    omega
  have hrcheck := hcheck r.toNat hrmem
  have hrEven : evenOnly = true → r.toNat % 2 = 0 := by
    intro hb
    have hm := mod_periodic (P:ℤ) 2 t r heP
    rw [← hn,heven hb] at hm
    omega
  have htest : (evenOnly && r.toNat%2 != 0) = false := by
    cases evenOnly <;> simp_all
  simp only [checkResidue,htest,Bool.false_eq_true,ite_false,beq_iff_eq] at hrcheck
  rw [hrnat] at hrcheck
  rw [hn,pattern_sum_eval _ _ _ _ hP' hrows,target_sum_eval _ _ _ _ htarget,hrcheck]

/-- Each original signed weight is retained. The rows in a group have
the same denominator, dimension and strict interval. -/
structure WeightGroup where
  pattern : Pattern
  weights : List ℤ
  deriving DecidableEq, Repr

def WeightGroup.expanded (g : WeightGroup) : List Pattern :=
  g.weights.map (fun w => {g.pattern with weight := w})

def WeightGroup.compressed (g : WeightGroup) : Pattern :=
  {g.pattern with weight := g.weights.sum}

theorem pattern_add_weight (P n : ℤ) (p : Pattern) (u v : ℤ) :
    patternValue P {p with weight := u+v} n =
      patternValue P {p with weight := u} n + patternValue P {p with weight := v} n := by
  unfold patternValue
  split_ifs <;> ring

theorem group_value (P n : ℤ) (p : Pattern) (ws : List ℤ) :
    patternSum P (ws.map fun w => {p with weight := w}) n =
      patternValue P {p with weight := ws.sum} n := by
  induction ws with
  | nil => simp [patternSum,patternValue]
  | cons w ws ih =>
    change patternValue P {p with weight := w} n +
      patternSum P (ws.map fun v => {p with weight := v}) n =
      patternValue P {p with weight := w+ws.sum} n
    rw [ih,pattern_add_weight]

/-- Grouping equal counting patterns preserves the entire signed sum. -/
theorem compression_sound (P n : ℤ) (groups : List WeightGroup) :
    patternSum P (groups.flatMap WeightGroup.expanded) n =
      patternSum P (groups.map WeightGroup.compressed) n := by
  induction groups with
  | nil => rfl
  | cons g rest ih =>
    simp only [List.flatMap_cons,List.map_cons,patternSum,List.map_append,List.sum_append,
      List.sum_cons]
    exact congrArg₂ (· + ·) (group_value P n g.pattern g.weights) ih

#print axioms interval_value_eq
#print axioms certificate_sound
#print axioms compression_sound

end ElementaryCountCore
