import RootCyclotomic.ChordRatioRows0
import RootCyclotomic.ChordRatioRows1
import RootCyclotomic.ChordRatioRows2
import RootCyclotomic.ChordRatioRows3
import RootCyclotomic.ChordRatioRows4
import RootCyclotomic.ChordRatioRows5
import RootCyclotomic.ChordRatioRows6
import RootCyclotomic.ChordRatioRows7

namespace PaperXI.ChordRatio

theorem all_separated_with_one (u : ℕ) (hu : u ∈ representatives) :
    ((1 : ZMod prime) :: (movingIndices u).map (scaling u)).Nodup := by
  rw [representative_list] at hu
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
  rcases hu with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact check_1
  · exact check_11
  · exact check_13
  · exact check_17
  · exact check_19
  · exact check_23
  · exact check_29
  · exact check_31
  · exact check_37
  · exact check_41
  · exact check_43
  · exact check_47
  · exact check_53
  · exact check_59
  · exact check_61
  · exact check_67
  · exact check_71
  · exact check_73
  · exact check_79
  · exact check_83
  · exact check_89
  · exact check_97
  · exact check_101
  · exact check_103
  · exact check_107
  · exact check_109
  · exact check_113
  · exact check_121
  · exact check_127
  · exact check_131
  · exact check_137
  · exact check_139
  · exact check_143
  · exact check_149
  · exact check_151
  · exact check_157
  · exact check_163
  · exact check_167
  · exact check_169
  · exact check_173
  · exact check_179
  · exact check_181
  · exact check_187
  · exact check_191
  · exact check_193
  · exact check_197
  · exact check_199
  · exact check_209

theorem all_separated (u : ℕ) (hu : u ∈ representatives) :
    ((movingIndices u).map (scaling u)).Nodup :=
  (List.nodup_cons.mp (all_separated_with_one u hu)).2

theorem all_nonfixed (u : ℕ) (hu : u ∈ representatives) (k : ℕ)
    (hk : k ∈ movingIndices u) : scaling u k ≠ 1 := by
  intro heq
  have hm : scaling u k ∈ (movingIndices u).map (scaling u) := List.mem_map.mpr ⟨k, hk, rfl⟩
  rw [heq] at hm
  exact (List.nodup_cons.mp (all_separated_with_one u hu)).1 hm

/-- Logical form of the separation certificate. -/
theorem scaling_injective {u k l : ℕ} (hu : u ∈ representatives)
    (hk : k ∈ movingIndices u) (hl : l ∈ movingIndices u)
    (heq : scaling u k = scaling u l) : k = l :=
  List.inj_on_of_nodup_map (all_separated u hu) hk hl heq


#print axioms scaling_injective
#print axioms all_nonfixed

end PaperXI.ChordRatio
