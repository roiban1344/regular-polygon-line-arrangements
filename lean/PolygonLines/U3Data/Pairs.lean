import PolygonLines.Union
import PolygonLines.U3Data.CheckP0
import PolygonLines.U3Data.CheckP15
import PolygonLines.U3Data.CheckP27
import PolygonLines.U3Data.CheckP45
import PolygonLines.U3Data.CheckP64
import PolygonLines.U3Data.CheckP80
import PolygonLines.U3Data.CheckP92
import PolygonLines.U3Data.CheckP113
import PolygonLines.U3Data.CheckP133
import PolygonLines.U3Data.CheckP157
import PolygonLines.U3Data.CheckP192
import PolygonLines.U3Data.CheckP228
import PolygonLines.U3Data.CheckP255
import PolygonLines.U3Data.CheckP289
import PolygonLines.U3Data.CheckP297

/-! The pair checks of the union of the pieces of three lines, combined. -/

namespace PolygonLines.FL

theorem U3_pairs : ∀ i < U3u.C.length, checkPairs U3u i (i + 1) = true := by
  intro i hi
  rw [show U3u.C.length = 498 by decide +kernel] at hi
  rcases Nat.lt_or_ge i 15 with h | h0
  · exact pairs_of_range U3_P_0 (Nat.zero_le _) h
  rcases Nat.lt_or_ge i 27 with h | h1
  · exact pairs_of_range U3_P_15 h0 h
  rcases Nat.lt_or_ge i 45 with h | h2
  · exact pairs_of_range U3_P_27 h1 h
  rcases Nat.lt_or_ge i 64 with h | h3
  · exact pairs_of_range U3_P_45 h2 h
  rcases Nat.lt_or_ge i 80 with h | h4
  · exact pairs_of_range U3_P_64 h3 h
  rcases Nat.lt_or_ge i 92 with h | h5
  · exact pairs_of_range U3_P_80 h4 h
  rcases Nat.lt_or_ge i 113 with h | h6
  · exact pairs_of_range U3_P_92 h5 h
  rcases Nat.lt_or_ge i 133 with h | h7
  · exact pairs_of_range U3_P_113 h6 h
  rcases Nat.lt_or_ge i 157 with h | h8
  · exact pairs_of_range U3_P_133 h7 h
  rcases Nat.lt_or_ge i 192 with h | h9
  · exact pairs_of_range U3_P_157 h8 h
  rcases Nat.lt_or_ge i 228 with h | h10
  · exact pairs_of_range U3_P_192 h9 h
  rcases Nat.lt_or_ge i 255 with h | h11
  · exact pairs_of_range U3_P_228 h10 h
  rcases Nat.lt_or_ge i 289 with h | h12
  · exact pairs_of_range U3_P_255 h11 h
  rcases Nat.lt_or_ge i 297 with h | h13
  · exact pairs_of_range U3_P_289 h12 h
  exact pairs_of_range U3_P_297 h13 hi

end PolygonLines.FL
