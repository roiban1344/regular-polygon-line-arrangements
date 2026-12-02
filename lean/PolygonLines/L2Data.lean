import PolygonLines.QPFlat
import PolygonLines.Count2

/-!
# The parallel pairs

The counting data of the flat `p₀ + p₁ = p₂` in `Lam 3 n` (generated), and the formula
`#Lset n 2 = C(n - 1, 3) - cntFn 3 F2 n` (`card_Lset2_cnt`).
-/

namespace PolygonLines.FL

/-- The counting data of the flat `p₀ + p₁ = p₂` (generated). -/
def F2 : FlatCnt := ⟨2,[[1,1,-1,0]],[0,0,0],1,[[-1,1,0],[1,0,1]],[[0,1,0],[1,1,0]],1,[[0],[0],[-1]],[0,0,0],1,0,1,0,1,⟨[(0,1),(1,2),(1,1)],[(0,1),(0,3)],⟨0,0,1⟩,⟨0,0,3⟩⟩,0,[],[]⟩

theorem F2_check : checkFlatCnt 3 F2 = true := by decide +kernel

theorem F2_R : F2.R = [S3.H2row] := by decide +kernel

theorem F2_qp : qpOK 3 2520 F2 = true := by decide +kernel

/-- **The number of nested pairs that meet.** -/
theorem card_Lset2_cnt {n : ℕ} (hn : 0 < n) :
    ((Lset n 2).card : ℤ) = ((n - 1).choose 3 : ℕ) - cntFn 3 F2 n := by
  rw [S3.card_Lset2_eq hn, ← F2_R, E_eq_cntFn (by norm_num) F2_check hn]

end PolygonLines.FL
