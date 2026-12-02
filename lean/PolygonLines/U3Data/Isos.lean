import PolygonLines.Union
import PolygonLines.U3Data.CheckI0
import PolygonLines.U3Data.CheckI200
import PolygonLines.U3Data.CheckI400
import PolygonLines.U3Data.CheckI600
import PolygonLines.U3Data.CheckI800
import PolygonLines.U3Data.CheckI1000
import PolygonLines.U3Data.CheckI1200
import PolygonLines.U3Data.CheckI1400
import PolygonLines.U3Data.CheckI1600
import PolygonLines.U3Data.CheckI1800
import PolygonLines.U3Data.CheckI2000

/-! The checks of the isolated points of the union of the pieces of three lines, combined. -/

namespace PolygonLines.FL

theorem U3_iso : ∀ q < U3u.iso.length, checkIso U3u q (q + 1) = true := by
  intro q hq
  rw [show U3u.iso.length = 2148 by decide +kernel] at hq
  rcases Nat.lt_or_ge q 200 with h | h0
  · exact iso_of_range U3_I_0 (Nat.zero_le _) h
  rcases Nat.lt_or_ge q 400 with h | h1
  · exact iso_of_range U3_I_200 h0 h
  rcases Nat.lt_or_ge q 600 with h | h2
  · exact iso_of_range U3_I_400 h1 h
  rcases Nat.lt_or_ge q 800 with h | h3
  · exact iso_of_range U3_I_600 h2 h
  rcases Nat.lt_or_ge q 1000 with h | h4
  · exact iso_of_range U3_I_800 h3 h
  rcases Nat.lt_or_ge q 1200 with h | h5
  · exact iso_of_range U3_I_1000 h4 h
  rcases Nat.lt_or_ge q 1400 with h | h6
  · exact iso_of_range U3_I_1200 h5 h
  rcases Nat.lt_or_ge q 1600 with h | h7
  · exact iso_of_range U3_I_1400 h6 h
  rcases Nat.lt_or_ge q 1800 with h | h8
  · exact iso_of_range U3_I_1600 h7 h
  rcases Nat.lt_or_ge q 2000 with h | h9
  · exact iso_of_range U3_I_1800 h8 h
  exact iso_of_range U3_I_2000 h9 hq

end PolygonLines.FL
