-- Generated from the Paper XV moment and final coefficient CSVs.
import ElementaryCountRows
import ElementaryCountFinalCore

namespace ElementaryCountCore

set_option maxRecDepth 10000

def interiorJoined : List Coefficient :=
  (interior3Target.map (fun c => c.scale (-280))) ++
  (interior4Target.map (fun c => c.scale (315))) ++
  (interior5Target.map (fun c => c.scale (-336))) ++
  (interior6Target.map (fun c => c.scale (350))) ++
  (interior7Target.map (fun c => c.scale (-360)))

def interiorFinalGroups : List CoefficientGroup :=
  [⟨2, [⟨2, -63840, 40320, -4200⟩]⟩,
   ⟨4, [⟨4, -30240, 0, 0⟩]⟩,
   ⟨6, [⟨6, 1424640, -241920, 0⟩, ⟨6, -665280, 110880, 0⟩, ⟨6, 120960, -20160, 0⟩]⟩,
   ⟨12, [⟨12, 1330560, 0, 0⟩, ⟨12, -604800, 0, 0⟩, ⟨12, 120960, 0, 0⟩]⟩,
   ⟨18, [⟨18, 1451520, 0, 0⟩, ⟨18, -241920, 0, 0⟩]⟩,
   ⟨24, [⟨24, 967680, 0, 0⟩, ⟨24, -423360, 0, 0⟩, ⟨24, 161280, 0, 0⟩]⟩,
   ⟨30, [⟨30, -3870720, 0, 0⟩, ⟨30, 5745600, 0, 0⟩, ⟨30, -3628800, 0, 0⟩, ⟨30, 1108800, 0, 0⟩, ⟨30, -120960, 0, 0⟩]⟩,
   ⟨42, [⟨42, -2903040, 0, 0⟩, ⟨42, 1572480, 0, 0⟩, ⟨42, -322560, 0, 0⟩]⟩,
   ⟨60, [⟨60, -10644480, 0, 0⟩, ⟨60, 6894720, 0, 0⟩, ⟨60, -4838400, 0, 0⟩, ⟨60, 2419200, 0, 0⟩, ⟨60, -483840, 0, 0⟩]⟩,
   ⟨84, [⟨84, -3870720, 0, 0⟩, ⟨84, 1451520, 0, 0⟩, ⟨84, -483840, 0, 0⟩]⟩,
   ⟨90, [⟨90, -1935360, 0, 0⟩]⟩,
   ⟨120, [⟨120, -3870720, 0, 0⟩, ⟨120, 1451520, 0, 0⟩, ⟨120, -483840, 0, 0⟩]⟩,
   ⟨210, [⟨210, -1935360, 0, 0⟩]⟩]

def interiorFinalCoefficients : List Coefficient :=
  [⟨2, -63840, 40320, -4200⟩,
   ⟨4, -30240, 0, 0⟩,
   ⟨6, 880320, -151200, 0⟩,
   ⟨12, 846720, 0, 0⟩,
   ⟨18, 1209600, 0, 0⟩,
   ⟨24, 705600, 0, 0⟩,
   ⟨30, -766080, 0, 0⟩,
   ⟨42, -1653120, 0, 0⟩,
   ⟨60, -6652800, 0, 0⟩,
   ⟨84, -2903040, 0, 0⟩,
   ⟨90, -1935360, 0, 0⟩,
   ⟨120, -2903040, 0, 0⟩,
   ⟨210, -1935360, 0, 0⟩]

private theorem interior_joined_perm :
    interiorJoined.Perm (interiorFinalGroups.flatMap CoefficientGroup.rows) := by
  apply List.isPerm_iff.mp
  decide +kernel

private theorem interior_groups_merge :
    interiorFinalGroups.map CoefficientGroup.merged = interiorFinalCoefficients := by decide +kernel

def interiorMomentCorrection (n : ℤ) : ℤ :=
  (-280)*patternSum 2520 (interior3Groups.flatMap WeightGroup.expanded) n +
  (315)*patternSum 2520 (interior4Groups.flatMap WeightGroup.expanded) n +
  (-336)*patternSum 840 (interior5Groups.flatMap WeightGroup.expanded) n +
  (350)*patternSum 60 (interior6Groups.flatMap WeightGroup.expanded) n +
  (-360)*patternSum 60 (interior7Groups.flatMap WeightGroup.expanded) n

theorem interior_correction (n : ℤ) :
    interiorMomentCorrection n = targetSum interiorFinalCoefficients n := by
  have h := targetSum_perm interior_joined_perm n
  have hgroups : interiorFinalGroups.all (fun g =>
      g.rows.all (fun c => decide (c.divisor=g.divisor))) = true := by decide +kernel
  rw [target_group_sound _ _ (fun g hg c hc =>
    of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp hgroups g hg) c hc)),
    interior_groups_merge] at h
  simp only [interiorJoined,targetSum_append,targetSum_scale] at h
  rw [← interior3_count n, ← interior4_count n, ← interior5_count n, ← interior6_count n, ← interior7_count n] at h
  unfold interiorMomentCorrection
  linarith [h]

def exteriorJoined : List Coefficient :=
  (exterior3Target.map (fun c => c.scale (-2))) ++
  (exterior4Target.map (fun c => c.scale (3))) ++
  (exterior5Target.map (fun c => c.scale (-4))) ++
  (exterior6Target.map (fun c => c.scale (5))) ++
  (exterior7Target.map (fun c => c.scale (-6)))

def exteriorFinalGroups : List CoefficientGroup :=
  [⟨6, [⟨6, 5184, -864, 0⟩, ⟨6, -1872, 312, 0⟩, ⟨6, 288, -48, 0⟩]⟩,
   ⟨12, [⟨12, 4992, 0, 0⟩, ⟨12, -1728, 0, 0⟩, ⟨12, 288, 0, 0⟩]⟩,
   ⟨18, [⟨18, 6336, 0, 0⟩, ⟨18, -1152, 0, 0⟩]⟩,
   ⟨24, [⟨24, 4032, 0, 0⟩, ⟨24, -1152, 0, 0⟩, ⟨24, 384, 0, 0⟩]⟩,
   ⟨30, [⟨30, -10944, 0, 0⟩, ⟨30, 15696, 0, 0⟩, ⟨30, -9024, 0, 0⟩, ⟨30, 2640, 0, 0⟩, ⟨30, -288, 0, 0⟩]⟩,
   ⟨42, [⟨42, -10368, 0, 0⟩, ⟨42, 6912, 0, 0⟩, ⟨42, -1536, 0, 0⟩]⟩,
   ⟨60, [⟨60, -38016, 0, 0⟩, ⟨60, 18720, 0, 0⟩, ⟨60, -11520, 0, 0⟩, ⟨60, 5760, 0, 0⟩, ⟨60, -1152, 0, 0⟩]⟩,
   ⟨84, [⟨84, -13824, 0, 0⟩, ⟨84, 3456, 0, 0⟩, ⟨84, -1152, 0, 0⟩]⟩,
   ⟨90, [⟨90, -6912, 0, 0⟩]⟩,
   ⟨120, [⟨120, -13824, 0, 0⟩, ⟨120, 3456, 0, 0⟩, ⟨120, -1152, 0, 0⟩]⟩,
   ⟨210, [⟨210, -6912, 0, 0⟩]⟩]

def exteriorFinalCoefficients : List Coefficient :=
  [⟨6, 3600, -600, 0⟩,
   ⟨12, 3552, 0, 0⟩,
   ⟨18, 5184, 0, 0⟩,
   ⟨24, 3264, 0, 0⟩,
   ⟨30, -1920, 0, 0⟩,
   ⟨42, -4992, 0, 0⟩,
   ⟨60, -26208, 0, 0⟩,
   ⟨84, -11520, 0, 0⟩,
   ⟨90, -6912, 0, 0⟩,
   ⟨120, -11520, 0, 0⟩,
   ⟨210, -6912, 0, 0⟩]

private theorem exterior_joined_perm :
    exteriorJoined.Perm (exteriorFinalGroups.flatMap CoefficientGroup.rows) := by
  apply List.isPerm_iff.mp
  decide +kernel

private theorem exterior_groups_merge :
    exteriorFinalGroups.map CoefficientGroup.merged = exteriorFinalCoefficients := by decide +kernel

def exteriorMomentCorrection (n : ℤ) : ℤ :=
  (-2)*patternSum 2520 (exterior3Groups.flatMap WeightGroup.expanded) n +
  (3)*patternSum 2520 (exterior4Groups.flatMap WeightGroup.expanded) n +
  (-4)*patternSum 840 (exterior5Groups.flatMap WeightGroup.expanded) n +
  (5)*patternSum 60 (exterior6Groups.flatMap WeightGroup.expanded) n +
  (-6)*patternSum 60 (exterior7Groups.flatMap WeightGroup.expanded) n

theorem exterior_correction (n : ℤ) (heven : n%2=0) :
    exteriorMomentCorrection n = targetSum exteriorFinalCoefficients n := by
  have h := targetSum_perm exterior_joined_perm n
  have hgroups : exteriorFinalGroups.all (fun g =>
      g.rows.all (fun c => decide (c.divisor=g.divisor))) = true := by decide +kernel
  rw [target_group_sound _ _ (fun g hg c hc =>
    of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp hgroups g hg) c hc)),
    exterior_groups_merge] at h
  simp only [exteriorJoined,targetSum_append,targetSum_scale] at h
  rw [← exterior3_count n heven, ← exterior4_count n heven, ← exterior5_count n heven, ← exterior6_count n heven, ← exterior7_count n heven] at h
  unfold exteriorMomentCorrection
  linarith [h]

#print axioms interior_correction
#print axioms exterior_correction

end ElementaryCountCore
