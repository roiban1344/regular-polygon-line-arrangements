import PolygonLines.Search3Cover
import PolygonLines.S3Data.Splits
import PolygonLines.S3Data.Kept
import PolygonLines.Search3ConvDefs

/-!
# The leaves of the search, family by family

For each of the 118 families, every leaf of the search is kept (`keptF i`) or certified empty
(generated from the kernel checks of `S3Data`).
-/

namespace PolygonLines.S3

theorem cov0 : Cov [] keptF0 [0, 3, 1, 2, 4, 5] (init [0, 0, 0, 2310, 2310, 2310] []) := by
  have hk0 : ∀ P ∈ kept0, P ∈ keptF0 := fun P hP => by simp [keptF0, hP]
  exact cov_chunk chunk0 (hk0) _ (List.mem_cons_self)

theorem cov1 : Cov [] keptF1 [0, 3, 1, 2, 4, 5] (init [0, 0, 770, 1540, 2310, 2310] []) := by
  have hk1 : ∀ P ∈ kept1, P ∈ keptF1 := fun P hP => by simp [keptF1, hP]
  exact cov_chunk chunk1 (hk1) _ (List.mem_cons_self)

theorem cov2 : Cov [] keptF2 [0, 3, 1, 2, 4, 5] (init [0, 0, 924, 1540, 1848, 2310] []) := by
  have hk2 : ∀ P ∈ kept2, P ∈ keptF2 := fun P hP => by simp [keptF2, hP]
  exact cov_chunk chunk2 (hk2) _ (List.mem_cons_self)

theorem cov3 : Cov [] keptF3 [0, 3, 1, 2, 4, 5] (init [0, 0, 1155, 1155, 2310, 2310] []) := by
  have hk3 : ∀ P ∈ kept3, P ∈ keptF3 := fun P hP => by simp [keptF3, hP]
  exact cov_chunk chunk3 (hk3) _ (List.mem_cons_self)

theorem cov4 : Cov [] keptF4 [0, 3, 1, 2, 4, 5] (init [0, 0, 1155, 1540, 1540, 2310] []) := by
  have hk4 : ∀ P ∈ kept4, P ∈ keptF4 := fun P hP => by simp [keptF4, hP]
  exact cov_chunk chunk4 (hk4) _ (List.mem_cons_self)

theorem cov5 : Cov [] keptF5 [0, 3, 1, 2, 4, 5] (init [0, 0, 1540, 1540, 1540, 1540] []) := by
  have hk5 : ∀ P ∈ kept5, P ∈ keptF5 := fun P hP => by simp [keptF5, hP]
  exact cov_chunk chunk5 (hk5) _ (List.mem_cons_self)

theorem cov6 : Cov [] keptF6 [0, 3, 1, 2, 4, 5] (init [0, 110, 1320, 1430, 1540, 1980] []) := by
  have hk6 : ∀ P ∈ kept6, P ∈ keptF6 := fun P hP => by simp [keptF6, hP]
  exact cov_chunk chunk6 (hk6) _ (List.mem_cons_self)

theorem cov7 : Cov [] keptF7 [0, 3, 1, 2, 4, 5] (init [0, 154, 770, 1694, 1848, 2310] []) := by
  have hk7 : ∀ P ∈ kept7, P ∈ keptF7 := fun P hP => by simp [keptF7, hP]
  exact cov_chunk chunk7 (hk7) _ (List.mem_cons_self)

theorem cov8 : Cov [] keptF8 [0, 3, 1, 2, 4, 5] (init [0, 154, 924, 1694, 1848, 1848] []) := by
  have hk8 : ∀ P ∈ kept8, P ∈ keptF8 := fun P hP => by simp [keptF8, hP]
  exact cov_chunk chunk8 (hk8) _ (List.mem_cons_self)

theorem cov9 : Cov [] keptF9 [0, 3, 1, 2, 4, 5] (init [0, 154, 1078, 1540, 1694, 2002] []) := by
  have hk9 : ∀ P ∈ kept9, P ∈ keptF9 := fun P hP => by simp [keptF9, hP]
  exact cov_chunk chunk9 (hk9) _ (List.mem_cons_self)

theorem cov10 : Cov [] keptF10 [0, 3, 1, 2, 4, 5] (init [0, 154, 1155, 1540, 1694, 1848] []) := by
  have hk10 : ∀ P ∈ kept10, P ∈ keptF10 := fun P hP => by simp [keptF10, hP]
  exact cov_chunk chunk10 (hk10) _ (List.mem_cons_self)

theorem cov11 : Cov [] keptF11 [0, 3, 1, 2, 4, 5] (init [0, 308, 1232, 1386, 1540, 2310] []) := by
  have hk11 : ∀ P ∈ kept11, P ∈ keptF11 := fun P hP => by simp [keptF11, hP]
  exact cov_chunk chunk11 (hk11) _ (List.mem_cons_self)

theorem cov12 : Cov [] keptF12 [0, 3, 1, 2, 4, 5] (init [0, 330, 990, 1540, 1650, 2310] []) := by
  have hk12 : ∀ P ∈ kept12, P ∈ keptF12 := fun P hP => by simp [keptF12, hP]
  exact cov_chunk chunk12 (hk12) _ (List.mem_cons_self)

theorem cov13 : Cov [] keptF13 [0, 3, 1, 2, 4, 5] (init [0, 462, 616, 1540, 2156, 2310] []) := by
  have hk13 : ∀ P ∈ kept13, P ∈ keptF13 := fun P hP => by simp [keptF13, hP]
  exact cov_chunk chunk13 (hk13) _ (List.mem_cons_self)

theorem cov14 : Cov [] keptF14 [0, 3, 1, 2, 4, 5] (init [0, 462, 770, 1386, 2310, 2310] []) := by
  have hk14 : ∀ P ∈ kept14, P ∈ keptF14 := fun P hP => by simp [keptF14, hP]
  exact cov_chunk chunk14 (hk14) _ (List.mem_cons_self)

theorem cov15 : Cov [] keptF15 [0, 3, 1, 2, 4, 5] (init [0, 462, 924, 1386, 1848, 2310] []) := by
  have hk15 : ∀ P ∈ kept15, P ∈ keptF15 := fun P hP => by simp [keptF15, hP]
  exact cov_chunk chunk15 (hk15) _ (List.mem_cons_self)

theorem cov16 : Cov [] keptF16 [0, 3, 1, 2, 4, 5] (init [0, 462, 1155, 1386, 1540, 2310] []) := by
  have hk16 : ∀ P ∈ kept16, P ∈ keptF16 := fun P hP => by simp [keptF16, hP]
  exact cov_chunk chunk16 (hk16) _ (List.mem_cons_self)

theorem cov17 : Cov [] keptF17 [0, 3, 1, 2, 4, 5] (init [0, 462, 1386, 1540, 1540, 1540] []) := by
  have hk17 : ∀ P ∈ kept17, P ∈ keptF17 := fun P hP => by simp [keptF17, hP]
  exact cov_chunk chunk17 (hk17) _ (List.mem_cons_self)

theorem cov18 : Cov [] keptF18 [0, 3, 1, 2, 4, 5] (init [0, 550, 660, 1540, 1980, 2090] []) := by
  have hk18 : ∀ P ∈ kept18, P ∈ keptF18 := fun P hP => by simp [keptF18, hP]
  exact cov_chunk chunk18 (hk18) _ (List.mem_cons_self)

theorem cov19 : Cov [] keptF19 [0, 3, 1, 2, 4, 5] (init [0, 660, 770, 1320, 1980, 2310] []) := by
  have hk19 : ∀ P ∈ kept19, P ∈ keptF19 := fun P hP => by simp [keptF19, hP]
  exact cov_chunk chunk19 (hk19) _ (List.mem_cons_self)

theorem cov20 : Cov [] keptF20 [0, 3, 1, 2, 4, 5] (init [0, 660, 924, 1320, 1848, 1980] []) := by
  have hk20 : ∀ P ∈ kept20, P ∈ keptF20 := fun P hP => by simp [keptF20, hP]
  exact cov_chunk chunk20 (hk20) _ (List.mem_cons_self)

theorem cov21 : Cov [] keptF21 [0, 3, 1, 2, 4, 5] (init [0, 660, 1155, 1320, 1540, 1980] []) := by
  have hk21 : ∀ P ∈ kept21, P ∈ keptF21 := fun P hP => by simp [keptF21, hP]
  exact cov_chunk chunk21 (hk21) _ (List.mem_cons_self)

theorem cov22 : Cov [] keptF22 [0, 3, 1, 2, 4, 5] (init [0, 660, 1210, 1320, 1540, 1870] []) := by
  have hk22 : ∀ P ∈ kept22, P ∈ keptF22 := fun P hP => by simp [keptF22, hP]
  exact cov_chunk chunk22 (hk22) _ (List.mem_cons_self)

theorem cov23 : Cov [] keptF23 [0, 3, 1, 2, 4, 5] (init [0, 770, 770, 1155, 2310, 2310] []) := by
  have hk23 : ∀ P ∈ kept23, P ∈ keptF23 := fun P hP => by simp [keptF23, hP]
  exact cov_chunk chunk23 (hk23) _ (List.mem_cons_self)

theorem cov24 : Cov [] keptF24 [0, 3, 1, 2, 4, 5] (init [0, 770, 770, 1540, 1540, 2310] []) := by
  have hk24 : ∀ P ∈ kept24, P ∈ keptF24 := fun P hP => by simp [keptF24, hP]
  exact cov_chunk chunk24 (hk24) _ (List.mem_cons_self)

theorem cov25 : Cov [] keptF25 [0, 3, 1, 2, 4, 5] (init [0, 770, 924, 1078, 2002, 2310] []) := by
  have hk25 : ∀ P ∈ kept25, P ∈ keptF25 := fun P hP => by simp [keptF25, hP]
  exact cov_chunk chunk25 (hk25) _ (List.mem_cons_self)

theorem cov26 : Cov [] keptF26 [0, 3, 1, 2, 4, 5] (init [0, 770, 924, 1155, 1848, 2310] []) := by
  have hk26 : ∀ P ∈ kept26, P ∈ keptF26 := fun P hP => by simp [keptF26, hP]
  exact cov_chunk chunk26 (hk26) _ (List.mem_cons_self)

theorem cov27 : Cov [] keptF27 [0, 3, 1, 2, 4, 5] (init [0, 770, 924, 1540, 1540, 1848] []) := by
  have hk27 : ∀ P ∈ kept27, P ∈ keptF27 := fun P hP => by simp [keptF27, hP]
  exact cov_chunk chunk27 (hk27) _ (List.mem_cons_self)

theorem cov28 : Cov [] keptF28 [0, 3, 1, 2, 4, 5] (init [0, 770, 1155, 1155, 1540, 2310] []) := by
  have hk28 : ∀ P ∈ kept28, P ∈ keptF28 := fun P hP => by simp [keptF28, hP]
  exact cov_chunk chunk28 (hk28) _ (List.mem_cons_self)

theorem cov29 : Cov [] keptF29 [0, 3, 1, 2, 4, 5] (init [0, 924, 924, 1078, 1848, 2002] []) := by
  have hk29 : ∀ P ∈ kept29, P ∈ keptF29 := fun P hP => by simp [keptF29, hP]
  exact cov_chunk chunk29 (hk29) _ (List.mem_cons_self)

theorem cov30 : Cov [] keptF30 [0, 3, 1, 2, 4, 5] (init [0, 924, 924, 1155, 1848, 1848] []) := by
  have hk30 : ∀ P ∈ kept30, P ∈ keptF30 := fun P hP => by simp [keptF30, hP]
  exact cov_chunk chunk30 (hk30) _ (List.mem_cons_self)

theorem cov31 : Cov [] keptF31 [0, 3, 1, 2, 4, 5] (init [0, 924, 1078, 1155, 1540, 2002] []) := by
  have hk31 : ∀ P ∈ kept31, P ∈ keptF31 := fun P hP => by simp [keptF31, hP]
  exact cov_chunk chunk31 (hk31) _ (List.mem_cons_self)

theorem cov32 : Cov [] keptF32 [0, 3, 1, 2, 4, 5] (init [0, 924, 1155, 1155, 1540, 1848] []) := by
  have hk32 : ∀ P ∈ kept32, P ∈ keptF32 := fun P hP => by simp [keptF32, hP]
  exact cov_chunk chunk32 (hk32) _ (List.mem_cons_self)

theorem cov33 : Cov [] keptF33 [0, 3, 1, 2, 4, 5] (init [0, 1155, 1155, 1155, 1155, 2310] []) := by
  have hk33 : ∀ P ∈ kept33, P ∈ keptF33 := fun P hP => by simp [keptF33, hP]
  exact cov_chunk chunk33 (hk33) _ (List.mem_cons_self)

theorem cov34 : Cov [] keptF34 [0, 3, 1, 2, 4, 5] (init [0, 1155, 1155, 1155, 1540, 1540] []) := by
  have hk34 : ∀ P ∈ kept34, P ∈ keptF34 := fun P hP => by simp [keptF34, hP]
  exact cov_chunk chunk34 (hk34) _ (List.mem_cons_self)

theorem cov35 : Cov [] keptF35 [0, 3, 1, 2, 4, 5] (init [110, 462, 1320, 1386, 1430, 1980] []) := by
  have hk35 : ∀ P ∈ kept35, P ∈ keptF35 := fun P hP => by simp [keptF35, hP]
  exact cov_chunk chunk35 (hk35) _ (List.mem_cons_self)

theorem cov36 : Cov [] keptF36 [0, 3, 1, 2, 4, 5] (init [110, 550, 770, 1430, 1980, 2090] []) := by
  have hk36 : ∀ P ∈ kept36, P ∈ keptF36 := fun P hP => by simp [keptF36, hP]
  exact cov_chunk chunk36 (hk36) _ (List.mem_cons_self)

theorem cov37 : Cov [] keptF37 [0, 3, 1, 2, 4, 5] (init [110, 770, 1155, 1320, 1430, 1980] []) := by
  have hk37 : ∀ P ∈ kept37, P ∈ keptF37 := fun P hP => by simp [keptF37, hP]
  exact cov_chunk chunk37 (hk37) _ (List.mem_cons_self)

theorem cov38 : Cov [] keptF38 [0, 3, 1, 2, 4, 5] (init [110, 770, 1210, 1320, 1430, 1870] []) := by
  have hk38 : ∀ P ∈ kept38, P ∈ keptF38 := fun P hP => by simp [keptF38, hP]
  exact cov_chunk chunk38 (hk38) _ (List.mem_cons_self)

theorem cov39 : Cov [] keptF39 [0, 3, 1, 2, 4, 5] (init [154, 330, 990, 1650, 1694, 1848] []) := by
  have hk39 : ∀ P ∈ kept39, P ∈ keptF39 := fun P hP => by simp [keptF39, hP]
  exact cov_chunk chunk39 (hk39) _ (List.mem_cons_self)

theorem cov40 : Cov [] keptF40 [0, 3, 1, 2, 4, 5] (init [154, 770, 1155, 1155, 1694, 1848] []) := by
  have hk40 : ∀ P ∈ kept40, P ∈ keptF40 := fun P hP => by simp [keptF40, hP]
  exact cov_chunk chunk40 (hk40) _ (List.mem_cons_self)

theorem cov41 : Cov [] keptF41 [0, 3, 1, 2, 4, 5] (init [210, 630, 1050, 1470, 1540, 1890] []) := by
  have hk41 : ∀ P ∈ kept41, P ∈ keptF41 := fun P hP => by simp [keptF41, hP]
  exact cov_chunk chunk41 (hk41) _ (List.mem_cons_self)

theorem cov42 : Cov [] keptF42 [0, 3, 1, 2, 4, 5] (init [220, 330, 770, 1650, 1760, 2310] []) := by
  have hk42 : ∀ P ∈ kept42, P ∈ keptF42 := fun P hP => by simp [keptF42, hP]
  exact cov_chunk chunk42 (hk42) _ (List.mem_cons_self)

theorem cov43 : Cov [] keptF43 [0, 3, 1, 2, 4, 5] (init [220, 330, 880, 1540, 1760, 2200] []) := by
  have hk43 : ∀ P ∈ kept43, P ∈ keptF43 := fun P hP => by simp [keptF43, hP]
  exact cov_chunk chunk43 (hk43) _ (List.mem_cons_self)

theorem cov44 : Cov [] keptF44 [0, 3, 1, 2, 4, 5] (init [220, 330, 924, 1650, 1760, 1848] []) := by
  have hk44 : ∀ P ∈ kept44, P ∈ keptF44 := fun P hP => by simp [keptF44, hP]
  exact cov_chunk chunk44 (hk44) _ (List.mem_cons_self)

theorem cov45 : Cov [] keptF45 [0, 3, 1, 2, 4, 5] (init [220, 330, 1155, 1540, 1650, 1760] []) := by
  have hk45 : ∀ P ∈ kept45, P ∈ keptF45 := fun P hP => by simp [keptF45, hP]
  exact cov_chunk chunk45 (hk45) _ (List.mem_cons_self)

theorem cov46 : Cov [] keptF46 [0, 3, 1, 2, 4, 5] (init [220, 440, 1100, 1540, 1650, 1760] []) := by
  have hk46 : ∀ P ∈ kept46, P ∈ keptF46 := fun P hP => by simp [keptF46, hP]
  exact cov_chunk chunk46 (hk46) _ (List.mem_cons_self)

theorem cov47 : Cov [] keptF47 [0, 3, 1, 2, 4, 5] (init [308, 462, 1232, 1386, 1386, 2310] []) := by
  have hk47 : ∀ P ∈ kept47, P ∈ keptF47 := fun P hP => by simp [keptF47, hP]
  exact cov_chunk chunk47 (hk47) _ (List.mem_cons_self)

theorem cov48 : Cov [] keptF48 [0, 3, 1, 2, 4, 5] (init [308, 616, 770, 1232, 2156, 2310] []) := by
  have hk48 : ∀ P ∈ kept48, P ∈ keptF48 := fun P hP => by simp [keptF48, hP]
  exact cov_chunk chunk48 (hk48) _ (List.mem_cons_self)

theorem cov49 : Cov [] keptF49 [0, 3, 1, 2, 4, 5] (init [308, 660, 1232, 1320, 1386, 1980] []) := by
  have hk49 : ∀ P ∈ kept49, P ∈ keptF49 := fun P hP => by simp [keptF49, hP]
  exact cov_chunk chunk49 (hk49) _ (List.mem_cons_self)

theorem cov50 : Cov [] keptF50 [0, 3, 1, 2, 4, 5] (init [308, 770, 1155, 1232, 1386, 2310] []) := by
  have hk50 : ∀ P ∈ kept50, P ∈ keptF50 := fun P hP => by simp [keptF50, hP]
  exact cov_chunk chunk50 (hk50) _ (List.mem_cons_self)

theorem cov51 : Cov [] keptF51 [0, 3, 1, 2, 4, 5] (init [308, 1155, 1155, 1232, 1386, 1540] []) := by
  have hk51 : ∀ P ∈ kept51, P ∈ keptF51 := fun P hP => by simp [keptF51, hP]
  exact cov_chunk chunk51 (hk51) _ (List.mem_cons_self)

theorem cov52 : Cov [] keptF52 [0, 3, 1, 2, 4, 5] (init [330, 462, 990, 1386, 1650, 2310] []) := by
  have hk52 : ∀ P ∈ kept52, P ∈ keptF52 := fun P hP => by simp [keptF52, hP]
  exact cov_chunk chunk52 (hk52) _ (List.mem_cons_self)

theorem cov53 : Cov [] keptF53 [0, 3, 1, 2, 4, 5] (init [330, 770, 880, 990, 2200, 2310] []) := by
  have hk53 : ∀ P ∈ kept53, P ∈ keptF53 := fun P hP => by simp [keptF53, hP]
  exact cov_chunk chunk53 (hk53) _ (List.mem_cons_self)

theorem cov54 : Cov [] keptF54 [0, 3, 1, 2, 4, 5] (init [330, 770, 990, 1155, 1650, 2310] []) := by
  have hk54 : ∀ P ∈ kept54, P ∈ keptF54 := fun P hP => by simp [keptF54, hP]
  exact cov_chunk chunk54 (hk54) _ (List.mem_cons_self)

theorem cov55 : Cov [] keptF55 [0, 3, 1, 2, 4, 5] (init [330, 880, 924, 990, 1848, 2200] []) := by
  have hk55 : ∀ P ∈ kept55, P ∈ keptF55 := fun P hP => by simp [keptF55, hP]
  exact cov_chunk chunk55 (hk55) _ (List.mem_cons_self)

theorem cov56 : Cov [] keptF56 [0, 3, 1, 2, 4, 5] (init [330, 880, 990, 1155, 1540, 2200] []) := by
  have hk56 : ∀ P ∈ kept56, P ∈ keptF56 := fun P hP => by simp [keptF56, hP]
  exact cov_chunk chunk56 (hk56) _ (List.mem_cons_self)

theorem cov57 : Cov [] keptF57 [0, 3, 1, 2, 4, 5] (init [330, 924, 990, 1078, 1650, 2002] []) := by
  have hk57 : ∀ P ∈ kept57, P ∈ keptF57 := fun P hP => by simp [keptF57, hP]
  exact cov_chunk chunk57 (hk57) _ (List.mem_cons_self)

theorem cov58 : Cov [] keptF58 [0, 3, 1, 2, 4, 5] (init [330, 924, 990, 1155, 1650, 1848] []) := by
  have hk58 : ∀ P ∈ kept58, P ∈ keptF58 := fun P hP => by simp [keptF58, hP]
  exact cov_chunk chunk58 (hk58) _ (List.mem_cons_self)

theorem cov59 : Cov [] keptF59 [0, 3, 1, 2, 4, 5] (init [330, 990, 1155, 1155, 1540, 1650] []) := by
  have hk59 : ∀ P ∈ kept59, P ∈ keptF59 := fun P hP => by simp [keptF59, hP]
  exact cov_chunk chunk59 (hk59) _ (List.mem_cons_self)

theorem cov60 : Cov [] keptF60 [0, 3, 1, 2, 4, 5] (init [420, 770, 840, 1260, 1680, 2100] []) := by
  have hk60 : ∀ P ∈ kept60, P ∈ keptF60 := fun P hP => by simp [keptF60, hP]
  exact cov_chunk chunk60 (hk60) _ (List.mem_cons_self)

theorem cov61 : Cov [] keptF61 [0, 3, 1, 2, 4, 5] (init [440, 770, 990, 1100, 1650, 2310] []) := by
  have hk61 : ∀ P ∈ kept61, P ∈ keptF61 := fun P hP => by simp [keptF61, hP]
  exact cov_chunk chunk61 (hk61) _ (List.mem_cons_self)

theorem cov62 : Cov [] keptF62 [0, 3, 1, 2, 4, 5] (init [440, 880, 990, 1100, 1540, 2200] []) := by
  have hk62 : ∀ P ∈ kept62, P ∈ keptF62 := fun P hP => by simp [keptF62, hP]
  exact cov_chunk chunk62 (hk62) _ (List.mem_cons_self)

theorem cov63 : Cov [] keptF63 [0, 3, 1, 2, 4, 5] (init [440, 924, 990, 1100, 1650, 1848] []) := by
  have hk63 : ∀ P ∈ kept63, P ∈ keptF63 := fun P hP => by simp [keptF63, hP]
  exact cov_chunk chunk63 (hk63) _ (List.mem_cons_self)

theorem cov64 : Cov [] keptF64 [0, 3, 1, 2, 4, 5] (init [440, 990, 1100, 1155, 1540, 1650] []) := by
  have hk64 : ∀ P ∈ kept64, P ∈ keptF64 := fun P hP => by simp [keptF64, hP]
  exact cov_chunk chunk64 (hk64) _ (List.mem_cons_self)

theorem cov65 : Cov [] keptF65 [0, 3, 1, 2, 4, 5] (init [462, 462, 616, 1386, 2156, 2310] []) := by
  have hk65 : ∀ P ∈ kept65, P ∈ keptF65 := fun P hP => by simp [keptF65, hP]
  exact cov_chunk chunk65 (hk65) _ (List.mem_cons_self)

theorem cov66 : Cov [] keptF66 [0, 3, 1, 2, 4, 5] (init [462, 462, 1155, 1386, 1386, 2310] []) := by
  have hk66 : ∀ P ∈ kept66, P ∈ keptF66 := fun P hP => by simp [keptF66, hP]
  exact cov_chunk chunk66 (hk66) _ (List.mem_cons_self)

theorem cov67 : Cov [] keptF67 [0, 3, 1, 2, 4, 5] (init [462, 462, 1386, 1386, 1540, 1540] []) := by
  have hk67 : ∀ P ∈ kept67, P ∈ keptF67 := fun P hP => by simp [keptF67, hP]
  exact cov_chunk chunk67 (hk67) _ (List.mem_cons_self)

theorem cov68 : Cov [] keptF68 [0, 3, 1, 2, 4, 5] (init [462, 550, 660, 1386, 1980, 2090] []) := by
  have hk68 : ∀ P ∈ kept68, P ∈ keptF68 := fun P hP => by simp [keptF68, hP]
  exact cov_chunk chunk68 (hk68) _ (List.mem_cons_self)

theorem cov69 : Cov [] keptF69 [0, 3, 1, 2, 4, 5] (init [462, 616, 660, 1320, 1980, 2156] []) := by
  have hk69 : ∀ P ∈ kept69, P ∈ keptF69 := fun P hP => by simp [keptF69, hP]
  exact cov_chunk chunk69 (hk69) _ (List.mem_cons_self)

theorem cov70 : Cov [] keptF70 [0, 3, 1, 2, 4, 5] (init [462, 616, 770, 1155, 2156, 2310] []) := by
  have hk70 : ∀ P ∈ kept70, P ∈ keptF70 := fun P hP => by simp [keptF70, hP]
  exact cov_chunk chunk70 (hk70) _ (List.mem_cons_self)

theorem cov71 : Cov [] keptF71 [0, 3, 1, 2, 4, 5] (init [462, 616, 1155, 1155, 1540, 2156] []) := by
  have hk71 : ∀ P ∈ kept71, P ∈ keptF71 := fun P hP => by simp [keptF71, hP]
  exact cov_chunk chunk71 (hk71) _ (List.mem_cons_self)

theorem cov72 : Cov [] keptF72 [0, 3, 1, 2, 4, 5] (init [462, 660, 1155, 1320, 1386, 1980] []) := by
  have hk72 : ∀ P ∈ kept72, P ∈ keptF72 := fun P hP => by simp [keptF72, hP]
  exact cov_chunk chunk72 (hk72) _ (List.mem_cons_self)

theorem cov73 : Cov [] keptF73 [0, 3, 1, 2, 4, 5] (init [462, 660, 1210, 1320, 1386, 1870] []) := by
  have hk73 : ∀ P ∈ kept73, P ∈ keptF73 := fun P hP => by simp [keptF73, hP]
  exact cov_chunk chunk73 (hk73) _ (List.mem_cons_self)

theorem cov74 : Cov [] keptF74 [0, 3, 1, 2, 4, 5] (init [462, 770, 770, 1386, 1540, 2310] []) := by
  have hk74 : ∀ P ∈ kept74, P ∈ keptF74 := fun P hP => by simp [keptF74, hP]
  exact cov_chunk chunk74 (hk74) _ (List.mem_cons_self)

theorem cov75 : Cov [] keptF75 [0, 3, 1, 2, 4, 5] (init [462, 770, 924, 1386, 1540, 1848] []) := by
  have hk75 : ∀ P ∈ kept75, P ∈ keptF75 := fun P hP => by simp [keptF75, hP]
  exact cov_chunk chunk75 (hk75) _ (List.mem_cons_self)

theorem cov76 : Cov [] keptF76 [0, 3, 1, 2, 4, 5] (init [462, 770, 1155, 1155, 1386, 2310] []) := by
  have hk76 : ∀ P ∈ kept76, P ∈ keptF76 := fun P hP => by simp [keptF76, hP]
  exact cov_chunk chunk76 (hk76) _ (List.mem_cons_self)

theorem cov77 : Cov [] keptF77 [0, 3, 1, 2, 4, 5] (init [462, 1155, 1155, 1155, 1386, 1540] []) := by
  have hk77 : ∀ P ∈ kept77, P ∈ keptF77 := fun P hP => by simp [keptF77, hP]
  exact cov_chunk chunk77 (hk77) _ (List.mem_cons_self)

theorem cov78 : Cov [] keptF78 [0, 3, 1, 2, 4, 5] (init [550, 660, 770, 1155, 1980, 2090] []) := by
  have hk78 : ∀ P ∈ kept78, P ∈ keptF78 := fun P hP => by simp [keptF78, hP]
  exact cov_chunk chunk78 (hk78) _ (List.mem_cons_self)

theorem cov79 : Cov [] keptF79 [0, 3, 1, 2, 4, 5] (init [550, 660, 770, 1210, 1870, 2090] []) := by
  have hk79 : ∀ P ∈ kept79, P ∈ keptF79 := fun P hP => by simp [keptF79, hP]
  exact cov_chunk chunk79 (hk79) _ (List.mem_cons_self)

theorem cov80 : Cov [] keptF80 [0, 3, 1, 2, 4, 5] (init [660, 770, 1155, 1155, 1320, 1980] []) := by
  have hk80 : ∀ P ∈ kept80, P ∈ keptF80 := fun P hP => by simp [keptF80, hP]
  exact cov_chunk chunk80 (hk80) _ (List.mem_cons_self)

theorem cov81 : Cov [] keptF81 [0, 3, 1, 2, 4, 5] (init [660, 770, 1155, 1210, 1320, 1870] []) := by
  have hk81 : ∀ P ∈ kept81, P ∈ keptF81 := fun P hP => by simp [keptF81, hP]
  exact cov_chunk chunk81 (hk81) _ (List.mem_cons_self)

theorem cov82 : Cov [] keptF82 [0, 3, 1, 2, 4, 5] (init [770, 770, 770, 770, 2310, 2310] []) := by
  have hk82 : ∀ P ∈ kept82, P ∈ keptF82 := fun P hP => by simp [keptF82, hP]
  exact cov_chunk chunk82 (hk82) _ (List.mem_cons_self)

theorem cov83 : Cov [] keptF83 [0, 3, 1, 2, 4, 5] (init [770, 770, 770, 924, 1848, 2310] []) := by
  have hk83 : ∀ P ∈ kept83, P ∈ keptF83 := fun P hP => by simp [keptF83, hP]
  exact cov_chunk chunk83 (hk83) _ (List.mem_cons_self)

theorem cov84 : Cov [] keptF84 [0, 3, 1, 2, 4, 5] (init [770, 770, 924, 924, 1848, 1848] []) := by
  have hk84 : ∀ P ∈ kept84, P ∈ keptF84 := fun P hP => by simp [keptF84, hP]
  exact cov_chunk chunk84 (hk84) _ (List.mem_cons_self)

theorem cov85 : Cov [] keptF85 [0, 3, 1, 2, 4, 5] (init [770, 770, 1155, 1155, 1155, 2310] []) := by
  have hk85 : ∀ P ∈ kept85, P ∈ keptF85 := fun P hP => by simp [keptF85, hP]
  exact cov_chunk chunk85 (hk85) _ (List.mem_cons_self)

theorem cov86 : Cov [] keptF86 [0, 3, 1, 2, 4, 5] (init [770, 924, 1078, 1155, 1155, 2002] []) := by
  have hk86 : ∀ P ∈ kept86, P ∈ keptF86 := fun P hP => by simp [keptF86, hP]
  exact cov_chunk chunk86 (hk86) _ (List.mem_cons_self)

theorem cov87 : Cov [] keptF87 [0, 3, 1, 2, 4, 5] (init [770, 924, 1155, 1155, 1155, 1848] []) := by
  have hk87 : ∀ P ∈ kept87, P ∈ keptF87 := fun P hP => by simp [keptF87, hP]
  exact cov_chunk chunk87 (hk87) _ (List.mem_cons_self)

theorem cov88 : Cov [] keptF88 [0, 3, 1, 2, 4, 5] (init [1155, 1155, 1155, 1155, 1155, 1155] []) := by
  have hk88 : ∀ P ∈ kept88, P ∈ keptF88 := fun P hP => by simp [keptF88, hP]
  exact cov_chunk chunk88 (hk88) _ (List.mem_cons_self)

theorem cov89 : Cov [3] keptF89 [0, 3, 1, 2, 4, 5] (init [] [3]) := by
  have hk89 : ∀ P ∈ kept89, P ∈ keptF89 := fun P hP => by simp [keptF89, hP]
  have hk90 : ∀ P ∈ kept90, P ∈ keptF89 := fun P hP => by simp [keptF89, hP]
  have hk91 : ∀ P ∈ kept91, P ∈ keptF89 := fun P hP => by simp [keptF89, hP]
  have hk92 : ∀ P ∈ kept92, P ∈ keptF89 := fun P hP => by simp [keptF89, hP]
  have hk93 : ∀ P ∈ kept93, P ∈ keptF89 := fun P hP => by simp [keptF89, hP]
  have hk94 : ∀ P ∈ kept94, P ∈ keptF89 := fun P hP => by simp [keptF89, hP]
  have hk95 : ∀ P ∈ kept95, P ∈ keptF89 := fun P hP => by simp [keptF89, hP]
  have hk96 : ∀ P ∈ kept96, P ∈ keptF89 := fun P hP => by simp [keptF89, hP]
  have hk97 : ∀ P ∈ kept97, P ∈ keptF89 := fun P hP => by simp [keptF89, hP]
  have hk98 : ∀ P ∈ kept98, P ∈ keptF89 := fun P hP => by simp [keptF89, hP]
  have hk99 : ∀ P ∈ kept99, P ∈ keptF89 := fun P hP => by simp [keptF89, hP]
  have hk100 : ∀ P ∈ kept100, P ∈ keptF89 := fun P hP => by simp [keptF89, hP]
  have hk101 : ∀ P ∈ kept101, P ∈ keptF89 := fun P hP => by simp [keptF89, hP]
  have hk102 : ∀ P ∈ kept102, P ∈ keptF89 := fun P hP => by simp [keptF89, hP]
  have hk103 : ∀ P ∈ kept103, P ∈ keptF89 := fun P hP => by simp [keptF89, hP]
  have hk104 : ∀ P ∈ kept104, P ∈ keptF89 := fun P hP => by simp [keptF89, hP]
  have hk105 : ∀ P ∈ kept105, P ∈ keptF89 := fun P hP => by simp [keptF89, hP]
  have hk106 : ∀ P ∈ kept106, P ∈ keptF89 := fun P hP => by simp [keptF89, hP]
  have hk107 : ∀ P ∈ kept107, P ∈ keptF89 := fun P hP => by simp [keptF89, hP]
  have hk108 : ∀ P ∈ kept108, P ∈ keptF89 := fun P hP => by simp [keptF89, hP]
  have hk109 : ∀ P ∈ kept109, P ∈ keptF89 := fun P hP => by simp [keptF89, hP]
  have hk110 : ∀ P ∈ kept110, P ∈ keptF89 := fun P hP => by simp [keptF89, hP]
  have hk111 : ∀ P ∈ kept111, P ∈ keptF89 := fun P hP => by simp [keptF89, hP]
  have hk112 : ∀ P ∈ kept112, P ∈ keptF89 := fun P hP => by simp [keptF89, hP]
  have hk113 : ∀ P ∈ kept113, P ∈ keptF89 := fun P hP => by simp [keptF89, hP]
  have hk114 : ∀ P ∈ kept114, P ∈ keptF89 := fun P hP => by simp [keptF89, hP]
  have hk115 : ∀ P ∈ kept115, P ∈ keptF89 := fun P hP => by simp [keptF89, hP]
  have hk116 : ∀ P ∈ kept116, P ∈ keptF89 := fun P hP => by simp [keptF89, hP]
  have hk117 : ∀ P ∈ kept117, P ∈ keptF89 := fun P hP => by simp [keptF89, hP]
  have hk118 : ∀ P ∈ kept118, P ∈ keptF89 := fun P hP => by simp [keptF89, hP]
  exact cov_split sp89 (cov_of_forall ⟨cov_split sp89_0 (cov_of_forall ⟨cov_chunk chunk89 (hk89) _ (List.mem_cons_self), cov_chunk chunk89 (hk89) _ (List.mem_cons_of_mem _ (List.mem_cons_self)), cov_chunk chunk89 (hk89) _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self))), cov_chunk chunk89 (hk89) _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self)))), cov_chunk chunk89 (hk89) _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self))))), cov_chunk chunk89 (hk89) _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self)))))), cov_chunk chunk89 (hk89) _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self))))))), cov_chunk chunk89 (hk89) _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self)))))))), cov_chunk chunk89 (hk89) _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self))))))))), cov_chunk chunk89 (hk89) _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self)))))))))), cov_chunk chunk90 (hk90) _ (List.mem_cons_self), cov_chunk chunk90 (hk90) _ (List.mem_cons_of_mem _ (List.mem_cons_self)), cov_chunk chunk90 (hk90) _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self))), cov_chunk chunk90 (hk90) _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self)))), cov_chunk chunk90 (hk90) _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self))))), cov_chunk chunk90 (hk90) _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self)))))), cov_chunk chunk90 (hk90) _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self))))))), cov_chunk chunk90 (hk90) _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self)))))))), cov_chunk chunk90 (hk90) _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self)))))))))⟩), cov_split sp89_1 (cov_of_forall ⟨cov_chunk chunk91 (hk91) _ (List.mem_cons_self), cov_chunk chunk91 (hk91) _ (List.mem_cons_of_mem _ (List.mem_cons_self)), cov_chunk chunk91 (hk91) _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self))), cov_chunk chunk91 (hk91) _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self)))), cov_chunk chunk91 (hk91) _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self))))), cov_chunk chunk91 (hk91) _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self)))))), cov_chunk chunk91 (hk91) _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self))))))), cov_chunk chunk91 (hk91) _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self)))))))), cov_chunk chunk91 (hk91) _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self))))))))), cov_chunk chunk91 (hk91) _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self)))))))))), cov_chunk chunk91 (hk91) _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self))))))))))), cov_chunk chunk92 (hk92) _ (List.mem_cons_self), cov_chunk chunk92 (hk92) _ (List.mem_cons_of_mem _ (List.mem_cons_self)), cov_chunk chunk92 (hk92) _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self))), cov_chunk chunk92 (hk92) _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self)))), cov_chunk chunk92 (hk92) _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self))))), cov_chunk chunk92 (hk92) _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self)))))), cov_chunk chunk92 (hk92) _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self))))))), cov_chunk chunk92 (hk92) _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self)))))))), cov_chunk chunk93 (hk93) _ (List.mem_cons_self), cov_chunk chunk93 (hk93) _ (List.mem_cons_of_mem _ (List.mem_cons_self))⟩), cov_split sp89_2 (cov_of_forall ⟨cov_chunk chunk94 (hk94) _ (List.mem_cons_self), cov_chunk chunk94 (hk94) _ (List.mem_cons_of_mem _ (List.mem_cons_self)), cov_chunk chunk94 (hk94) _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self))), cov_chunk chunk94 (hk94) _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self)))), cov_chunk chunk94 (hk94) _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self))))), cov_chunk chunk94 (hk94) _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self)))))), cov_chunk chunk94 (hk94) _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self))))))), cov_chunk chunk94 (hk94) _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self)))))))), cov_chunk chunk94 (hk94) _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self))))))))), cov_chunk chunk94 (hk94) _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self)))))))))), cov_chunk chunk95 (hk95) _ (List.mem_cons_self), cov_chunk chunk95 (hk95) _ (List.mem_cons_of_mem _ (List.mem_cons_self)), cov_chunk chunk95 (hk95) _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self))), cov_chunk chunk95 (hk95) _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self)))), cov_chunk chunk95 (hk95) _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self))))), cov_chunk chunk95 (hk95) _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self)))))), cov_chunk chunk95 (hk95) _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self))))))), cov_chunk chunk95 (hk95) _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self)))))))), cov_chunk chunk95 (hk95) _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self))))))))), cov_chunk chunk95 (hk95) _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self)))))))))), cov_chunk chunk96 (hk96) _ (List.mem_cons_self)⟩), cov_split sp89_3 (cov_of_forall ⟨cov_chunk chunk97 (hk97) _ (List.mem_cons_self), cov_chunk chunk97 (hk97) _ (List.mem_cons_of_mem _ (List.mem_cons_self)), cov_chunk chunk97 (hk97) _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self))), cov_chunk chunk97 (hk97) _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self)))), cov_chunk chunk97 (hk97) _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self))))), cov_chunk chunk97 (hk97) _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self)))))), cov_chunk chunk97 (hk97) _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self))))))), cov_chunk chunk97 (hk97) _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self)))))))), cov_chunk chunk97 (hk97) _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self))))))))), cov_chunk chunk98 (hk98) _ (List.mem_cons_self), cov_chunk chunk98 (hk98) _ (List.mem_cons_of_mem _ (List.mem_cons_self)), cov_chunk chunk98 (hk98) _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self))), cov_chunk chunk98 (hk98) _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self)))), cov_chunk chunk98 (hk98) _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self))))), cov_chunk chunk98 (hk98) _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self)))))), cov_chunk chunk98 (hk98) _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self))))))), cov_chunk chunk98 (hk98) _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self)))))))), cov_chunk chunk98 (hk98) _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self))))))))), cov_chunk chunk98 (hk98) _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self))))))))))⟩), cov_split sp89_4 (cov_of_forall ⟨cov_chunk chunk99 (hk99) _ (List.mem_cons_self), cov_chunk chunk99 (hk99) _ (List.mem_cons_of_mem _ (List.mem_cons_self)), cov_chunk chunk99 (hk99) _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self))), cov_chunk chunk99 (hk99) _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self)))), cov_chunk chunk99 (hk99) _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self))))), cov_chunk chunk99 (hk99) _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self)))))), cov_chunk chunk99 (hk99) _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self))))))), cov_chunk chunk99 (hk99) _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self)))))))), cov_chunk chunk99 (hk99) _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self))))))))), cov_chunk chunk99 (hk99) _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self)))))))))), cov_chunk chunk100 (hk100) _ (List.mem_cons_self), cov_chunk chunk100 (hk100) _ (List.mem_cons_of_mem _ (List.mem_cons_self)), cov_chunk chunk100 (hk100) _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self))), cov_chunk chunk100 (hk100) _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self)))), cov_chunk chunk100 (hk100) _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self))))), cov_chunk chunk100 (hk100) _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self)))))), cov_chunk chunk100 (hk100) _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self))))))), cov_chunk chunk100 (hk100) _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self)))))))), cov_chunk chunk100 (hk100) _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self)))))))))⟩), cov_split sp89_5 (cov_of_forall ⟨cov_chunk chunk101 (hk101) _ (List.mem_cons_self), cov_chunk chunk101 (hk101) _ (List.mem_cons_of_mem _ (List.mem_cons_self)), cov_chunk chunk101 (hk101) _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self))), cov_chunk chunk101 (hk101) _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self)))), cov_chunk chunk101 (hk101) _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self))))), cov_chunk chunk101 (hk101) _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self)))))), cov_chunk chunk101 (hk101) _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self))))))), cov_chunk chunk101 (hk101) _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self)))))))), cov_chunk chunk101 (hk101) _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self))))))))), cov_chunk chunk102 (hk102) _ (List.mem_cons_self), cov_chunk chunk102 (hk102) _ (List.mem_cons_of_mem _ (List.mem_cons_self)), cov_chunk chunk102 (hk102) _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self))), cov_chunk chunk102 (hk102) _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self)))), cov_chunk chunk102 (hk102) _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self))))), cov_chunk chunk102 (hk102) _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self)))))), cov_chunk chunk102 (hk102) _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self))))))), cov_chunk chunk102 (hk102) _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self)))))))), cov_chunk chunk102 (hk102) _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self))))))))), cov_chunk chunk102 (hk102) _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self)))))))))), cov_chunk chunk102 (hk102) _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self))))))))))), cov_chunk chunk103 (hk103) _ (List.mem_cons_self)⟩), cov_split sp89_6 (cov_of_forall ⟨cov_chunk chunk104 (hk104) _ (List.mem_cons_self), cov_chunk chunk104 (hk104) _ (List.mem_cons_of_mem _ (List.mem_cons_self)), cov_chunk chunk104 (hk104) _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self))), cov_chunk chunk104 (hk104) _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self)))), cov_chunk chunk104 (hk104) _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self))))), cov_chunk chunk104 (hk104) _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self)))))), cov_chunk chunk104 (hk104) _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self))))))), cov_chunk chunk104 (hk104) _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self)))))))), cov_chunk chunk104 (hk104) _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self))))))))), cov_chunk chunk104 (hk104) _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self)))))))))), cov_chunk chunk105 (hk105) _ (List.mem_cons_self), cov_chunk chunk105 (hk105) _ (List.mem_cons_of_mem _ (List.mem_cons_self)), cov_chunk chunk105 (hk105) _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self))), cov_chunk chunk105 (hk105) _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self)))), cov_chunk chunk105 (hk105) _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self))))), cov_chunk chunk105 (hk105) _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self)))))), cov_chunk chunk105 (hk105) _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self))))))), cov_chunk chunk105 (hk105) _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self)))))))), cov_chunk chunk105 (hk105) _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self))))))))), cov_chunk chunk105 (hk105) _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self)))))))))), cov_chunk chunk106 (hk106) _ (List.mem_cons_self)⟩), cov_split sp89_7 (cov_of_forall ⟨cov_chunk chunk107 (hk107) _ (List.mem_cons_self), cov_chunk chunk107 (hk107) _ (List.mem_cons_of_mem _ (List.mem_cons_self)), cov_chunk chunk107 (hk107) _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self))), cov_chunk chunk107 (hk107) _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self)))), cov_chunk chunk107 (hk107) _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self))))), cov_chunk chunk107 (hk107) _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self)))))), cov_chunk chunk107 (hk107) _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self))))))), cov_chunk chunk107 (hk107) _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self)))))))), cov_chunk chunk107 (hk107) _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self))))))))), cov_chunk chunk107 (hk107) _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self)))))))))), cov_chunk chunk108 (hk108) _ (List.mem_cons_self), cov_chunk chunk108 (hk108) _ (List.mem_cons_of_mem _ (List.mem_cons_self)), cov_chunk chunk108 (hk108) _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self))), cov_chunk chunk108 (hk108) _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self)))), cov_chunk chunk108 (hk108) _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self))))), cov_chunk chunk108 (hk108) _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self)))))), cov_chunk chunk108 (hk108) _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self))))))), cov_chunk chunk108 (hk108) _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self)))))))), cov_chunk chunk108 (hk108) _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self)))))))))⟩), cov_split sp89_8 (cov_of_forall ⟨cov_chunk chunk109 (hk109) _ (List.mem_cons_self), cov_chunk chunk109 (hk109) _ (List.mem_cons_of_mem _ (List.mem_cons_self)), cov_chunk chunk109 (hk109) _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self))), cov_chunk chunk109 (hk109) _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self)))), cov_chunk chunk109 (hk109) _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self))))), cov_chunk chunk109 (hk109) _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self)))))), cov_chunk chunk109 (hk109) _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self))))))), cov_chunk chunk109 (hk109) _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self)))))))), cov_chunk chunk109 (hk109) _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self))))))))), cov_chunk chunk109 (hk109) _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self)))))))))), cov_chunk chunk109 (hk109) _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self))))))))))), cov_chunk chunk110 (hk110) _ (List.mem_cons_self), cov_chunk chunk110 (hk110) _ (List.mem_cons_of_mem _ (List.mem_cons_self)), cov_chunk chunk110 (hk110) _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self))), cov_chunk chunk110 (hk110) _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self)))), cov_chunk chunk110 (hk110) _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self))))), cov_chunk chunk110 (hk110) _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self)))))), cov_chunk chunk110 (hk110) _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self))))))), cov_chunk chunk110 (hk110) _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self))))))))⟩), cov_split sp89_9 (cov_of_forall ⟨cov_chunk chunk111 (hk111) _ (List.mem_cons_self), cov_chunk chunk111 (hk111) _ (List.mem_cons_of_mem _ (List.mem_cons_self)), cov_chunk chunk111 (hk111) _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self))), cov_chunk chunk111 (hk111) _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self)))), cov_chunk chunk111 (hk111) _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self))))), cov_chunk chunk111 (hk111) _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self)))))), cov_chunk chunk111 (hk111) _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self))))))), cov_chunk chunk111 (hk111) _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self)))))))), cov_chunk chunk111 (hk111) _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self))))))))), cov_chunk chunk112 (hk112) _ (List.mem_cons_self), cov_chunk chunk112 (hk112) _ (List.mem_cons_of_mem _ (List.mem_cons_self)), cov_chunk chunk112 (hk112) _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self))), cov_chunk chunk112 (hk112) _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self)))), cov_chunk chunk112 (hk112) _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self))))), cov_chunk chunk112 (hk112) _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self)))))), cov_chunk chunk112 (hk112) _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self))))))), cov_chunk chunk112 (hk112) _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self)))))))), cov_chunk chunk112 (hk112) _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self))))))))), cov_chunk chunk113 (hk113) _ (List.mem_cons_self), cov_chunk chunk113 (hk113) _ (List.mem_cons_of_mem _ (List.mem_cons_self)), cov_chunk chunk113 (hk113) _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self)))⟩), cov_split sp89_10 (cov_of_forall ⟨cov_chunk chunk114 (hk114) _ (List.mem_cons_self), cov_chunk chunk114 (hk114) _ (List.mem_cons_of_mem _ (List.mem_cons_self)), cov_chunk chunk114 (hk114) _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self))), cov_chunk chunk114 (hk114) _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self)))), cov_chunk chunk114 (hk114) _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self))))), cov_chunk chunk114 (hk114) _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self)))))), cov_chunk chunk114 (hk114) _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self))))))), cov_chunk chunk114 (hk114) _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self)))))))), cov_chunk chunk114 (hk114) _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self))))))))), cov_chunk chunk114 (hk114) _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self)))))))))), cov_chunk chunk115 (hk115) _ (List.mem_cons_self), cov_chunk chunk115 (hk115) _ (List.mem_cons_of_mem _ (List.mem_cons_self)), cov_chunk chunk115 (hk115) _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self))), cov_chunk chunk115 (hk115) _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self)))), cov_chunk chunk115 (hk115) _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self))))), cov_chunk chunk115 (hk115) _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self)))))), cov_chunk chunk115 (hk115) _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self))))))), cov_chunk chunk116 (hk116) _ (List.mem_cons_self), cov_chunk chunk116 (hk116) _ (List.mem_cons_of_mem _ (List.mem_cons_self)), cov_chunk chunk116 (hk116) _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self))), cov_chunk chunk116 (hk116) _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self))))⟩), cov_split sp89_11 (cov_of_forall ⟨cov_chunk chunk117 (hk117) _ (List.mem_cons_self), cov_chunk chunk117 (hk117) _ (List.mem_cons_of_mem _ (List.mem_cons_self)), cov_chunk chunk117 (hk117) _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self))), cov_chunk chunk117 (hk117) _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self)))), cov_chunk chunk117 (hk117) _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self))))), cov_chunk chunk117 (hk117) _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self)))))), cov_chunk chunk117 (hk117) _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self))))))), cov_chunk chunk117 (hk117) _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self)))))))), cov_chunk chunk117 (hk117) _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self))))))))), cov_chunk chunk117 (hk117) _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self)))))))))), cov_chunk chunk117 (hk117) _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self))))))))))), cov_chunk chunk118 (hk118) _ (List.mem_cons_self), cov_chunk chunk118 (hk118) _ (List.mem_cons_of_mem _ (List.mem_cons_self)), cov_chunk chunk118 (hk118) _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self))), cov_chunk chunk118 (hk118) _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self)))), cov_chunk chunk118 (hk118) _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self))))), cov_chunk chunk118 (hk118) _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self)))))), cov_chunk chunk118 (hk118) _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self))))))), cov_chunk chunk118 (hk118) _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self))))))))⟩)⟩)

theorem cov90 : Cov [0] keptF90 [0, 3, 1, 2, 4, 5] (init [0, 0, 2310, 2310] [0]) := by
  have hk119 : ∀ P ∈ kept119, P ∈ keptF90 := fun P hP => by simp [keptF90, hP]
  exact cov_chunk chunk119 (hk119) _ (List.mem_cons_self)

theorem cov91 : Cov [0] keptF91 [0, 3, 1, 2, 4, 5] (init [0, 770, 1540, 2310] [0]) := by
  have hk120 : ∀ P ∈ kept120, P ∈ keptF91 := fun P hP => by simp [keptF91, hP]
  exact cov_chunk chunk120 (hk120) _ (List.mem_cons_self)

theorem cov92 : Cov [0] keptF92 [0, 3, 1, 2, 4, 5] (init [0, 924, 1540, 1848] [0]) := by
  have hk121 : ∀ P ∈ kept121, P ∈ keptF92 := fun P hP => by simp [keptF92, hP]
  have hk122 : ∀ P ∈ kept122, P ∈ keptF92 := fun P hP => by simp [keptF92, hP]
  exact cov_split sp92 (cov_of_forall ⟨cov_chunk chunk121 (hk121) _ (List.mem_cons_self), cov_chunk chunk121 (hk121) _ (List.mem_cons_of_mem _ (List.mem_cons_self)), cov_chunk chunk121 (hk121) _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self))), cov_chunk chunk121 (hk121) _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self)))), cov_chunk chunk121 (hk121) _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self))))), cov_chunk chunk121 (hk121) _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self)))))), cov_chunk chunk121 (hk121) _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self))))))), cov_chunk chunk122 (hk122) _ (List.mem_cons_self)⟩)

theorem cov93 : Cov [0] keptF93 [0, 3, 1, 2, 4, 5] (init [0, 1155, 1155, 2310] [0]) := by
  have hk123 : ∀ P ∈ kept123, P ∈ keptF93 := fun P hP => by simp [keptF93, hP]
  exact cov_chunk chunk123 (hk123) _ (List.mem_cons_self)

theorem cov94 : Cov [0] keptF94 [0, 3, 1, 2, 4, 5] (init [0, 1155, 1540, 1540] [0]) := by
  have hk124 : ∀ P ∈ kept124, P ∈ keptF94 := fun P hP => by simp [keptF94, hP]
  exact cov_chunk chunk124 (hk124) _ (List.mem_cons_self)

theorem cov95 : Cov [1] keptF95 [0, 3, 1, 2, 4, 5] (init [0, 1155, 2310] [1]) := by
  have hk125 : ∀ P ∈ kept125, P ∈ keptF95 := fun P hP => by simp [keptF95, hP]
  exact cov_chunk chunk125 (hk125) _ (List.mem_cons_self)

theorem cov96 : Cov [1] keptF96 [0, 3, 1, 2, 4, 5] (init [0, 1540, 1540] [1]) := by
  have hk126 : ∀ P ∈ kept126, P ∈ keptF96 := fun P hP => by simp [keptF96, hP]
  exact cov_chunk chunk126 (hk126) _ (List.mem_cons_self)

theorem cov97 : Cov [0] keptF97 [0, 3, 1, 2, 4, 5] (init [154, 770, 1694, 1848] [0]) := by
  have hk127 : ∀ P ∈ kept127, P ∈ keptF97 := fun P hP => by simp [keptF97, hP]
  have hk128 : ∀ P ∈ kept128, P ∈ keptF97 := fun P hP => by simp [keptF97, hP]
  have hk129 : ∀ P ∈ kept129, P ∈ keptF97 := fun P hP => by simp [keptF97, hP]
  have hk130 : ∀ P ∈ kept130, P ∈ keptF97 := fun P hP => by simp [keptF97, hP]
  exact cov_split sp97 (cov_of_forall ⟨cov_chunk chunk127 (hk127) _ (List.mem_cons_self), cov_chunk chunk127 (hk127) _ (List.mem_cons_of_mem _ (List.mem_cons_self)), cov_chunk chunk127 (hk127) _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self))), cov_chunk chunk127 (hk127) _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self)))), cov_chunk chunk127 (hk127) _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self))))), cov_chunk chunk127 (hk127) _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self)))))), cov_chunk chunk128 (hk128) _ (List.mem_cons_self), cov_chunk chunk128 (hk128) _ (List.mem_cons_of_mem _ (List.mem_cons_self)), cov_split sp97_8 (cov_of_forall ⟨cov_chunk chunk129 (hk129) _ (List.mem_cons_self), cov_chunk chunk129 (hk129) _ (List.mem_cons_of_mem _ (List.mem_cons_self)), cov_chunk chunk129 (hk129) _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self))), cov_chunk chunk129 (hk129) _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self)))), cov_chunk chunk129 (hk129) _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self))))), cov_chunk chunk129 (hk129) _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self)))))), cov_chunk chunk129 (hk129) _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self))))))), cov_chunk chunk129 (hk129) _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self)))))))), cov_chunk chunk129 (hk129) _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self))))))))), cov_chunk chunk129 (hk129) _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self)))))))))), cov_chunk chunk129 (hk129) _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self))))))))))), cov_chunk chunk129 (hk129) _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self)))))))))))), cov_chunk chunk129 (hk129) _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self))))))))))))), cov_chunk chunk129 (hk129) _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self)))))))))))))), cov_chunk chunk130 (hk130) _ (List.mem_cons_self)⟩)⟩)

theorem cov98 : Cov [0] keptF98 [0, 3, 1, 2, 4, 5] (init [308, 1232, 1386, 1540] [0]) := by
  have hk131 : ∀ P ∈ kept131, P ∈ keptF98 := fun P hP => by simp [keptF98, hP]
  have hk132 : ∀ P ∈ kept132, P ∈ keptF98 := fun P hP => by simp [keptF98, hP]
  have hk133 : ∀ P ∈ kept133, P ∈ keptF98 := fun P hP => by simp [keptF98, hP]
  exact cov_split sp98 (cov_of_forall ⟨cov_chunk chunk131 (hk131) _ (List.mem_cons_self), cov_chunk chunk131 (hk131) _ (List.mem_cons_of_mem _ (List.mem_cons_self)), cov_chunk chunk131 (hk131) _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self))), cov_chunk chunk131 (hk131) _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self)))), cov_chunk chunk131 (hk131) _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self))))), cov_chunk chunk132 (hk132) _ (List.mem_cons_self), cov_chunk chunk132 (hk132) _ (List.mem_cons_of_mem _ (List.mem_cons_self)), cov_chunk chunk132 (hk132) _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self))), cov_chunk chunk133 (hk133) _ (List.mem_cons_self)⟩)

theorem cov99 : Cov [0] keptF99 [0, 3, 1, 2, 4, 5] (init [330, 990, 1540, 1650] [0]) := by
  have hk134 : ∀ P ∈ kept134, P ∈ keptF99 := fun P hP => by simp [keptF99, hP]
  have hk135 : ∀ P ∈ kept135, P ∈ keptF99 := fun P hP => by simp [keptF99, hP]
  have hk136 : ∀ P ∈ kept136, P ∈ keptF99 := fun P hP => by simp [keptF99, hP]
  exact cov_split sp99 (cov_of_forall ⟨cov_chunk chunk134 (hk134) _ (List.mem_cons_self), cov_chunk chunk134 (hk134) _ (List.mem_cons_of_mem _ (List.mem_cons_self)), cov_chunk chunk134 (hk134) _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self))), cov_chunk chunk134 (hk134) _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self)))), cov_chunk chunk134 (hk134) _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self))))), cov_chunk chunk134 (hk134) _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self)))))), cov_chunk chunk135 (hk135) _ (List.mem_cons_self), cov_chunk chunk135 (hk135) _ (List.mem_cons_of_mem _ (List.mem_cons_self)), cov_chunk chunk136 (hk136) _ (List.mem_cons_self)⟩)

theorem cov100 : Cov [0] keptF100 [0, 3, 1, 2, 4, 5] (init [462, 616, 1540, 2156] [0]) := by
  have hk137 : ∀ P ∈ kept137, P ∈ keptF100 := fun P hP => by simp [keptF100, hP]
  have hk138 : ∀ P ∈ kept138, P ∈ keptF100 := fun P hP => by simp [keptF100, hP]
  have hk139 : ∀ P ∈ kept139, P ∈ keptF100 := fun P hP => by simp [keptF100, hP]
  have hk140 : ∀ P ∈ kept140, P ∈ keptF100 := fun P hP => by simp [keptF100, hP]
  exact cov_split sp100 (cov_of_forall ⟨cov_chunk chunk137 (hk137) _ (List.mem_cons_self), cov_chunk chunk137 (hk137) _ (List.mem_cons_of_mem _ (List.mem_cons_self)), cov_chunk chunk137 (hk137) _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self))), cov_chunk chunk137 (hk137) _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self)))), cov_chunk chunk137 (hk137) _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self))))), cov_chunk chunk138 (hk138) _ (List.mem_cons_self), cov_chunk chunk138 (hk138) _ (List.mem_cons_of_mem _ (List.mem_cons_self)), cov_chunk chunk138 (hk138) _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self))), cov_split sp100_8 (cov_of_forall ⟨cov_chunk chunk139 (hk139) _ (List.mem_cons_self), cov_chunk chunk139 (hk139) _ (List.mem_cons_of_mem _ (List.mem_cons_self)), cov_chunk chunk139 (hk139) _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self))), cov_chunk chunk139 (hk139) _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self)))), cov_chunk chunk139 (hk139) _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self))))), cov_chunk chunk139 (hk139) _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self)))))), cov_chunk chunk139 (hk139) _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self))))))), cov_chunk chunk139 (hk139) _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self)))))))), cov_chunk chunk139 (hk139) _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self))))))))), cov_chunk chunk139 (hk139) _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self)))))))))), cov_chunk chunk139 (hk139) _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self))))))))))), cov_chunk chunk139 (hk139) _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self)))))))))))), cov_chunk chunk139 (hk139) _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self))))))))))))), cov_chunk chunk139 (hk139) _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self)))))))))))))), cov_chunk chunk140 (hk140) _ (List.mem_cons_self)⟩)⟩)

theorem cov101 : Cov [0] keptF101 [0, 3, 1, 2, 4, 5] (init [462, 770, 1386, 2310] [0]) := by
  have hk141 : ∀ P ∈ kept141, P ∈ keptF101 := fun P hP => by simp [keptF101, hP]
  have hk142 : ∀ P ∈ kept142, P ∈ keptF101 := fun P hP => by simp [keptF101, hP]
  exact cov_split sp101 (cov_of_forall ⟨cov_chunk chunk141 (hk141) _ (List.mem_cons_self), cov_chunk chunk141 (hk141) _ (List.mem_cons_of_mem _ (List.mem_cons_self)), cov_chunk chunk141 (hk141) _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self))), cov_chunk chunk141 (hk141) _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self)))), cov_chunk chunk141 (hk141) _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self))))), cov_chunk chunk141 (hk141) _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self)))))), cov_chunk chunk141 (hk141) _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self))))))), cov_chunk chunk142 (hk142) _ (List.mem_cons_self)⟩)

theorem cov102 : Cov [0] keptF102 [0, 3, 1, 2, 4, 5] (init [462, 1155, 1386, 1540] [0]) := by
  have hk143 : ∀ P ∈ kept143, P ∈ keptF102 := fun P hP => by simp [keptF102, hP]
  have hk144 : ∀ P ∈ kept144, P ∈ keptF102 := fun P hP => by simp [keptF102, hP]
  have hk145 : ∀ P ∈ kept145, P ∈ keptF102 := fun P hP => by simp [keptF102, hP]
  exact cov_split sp102 (cov_of_forall ⟨cov_chunk chunk143 (hk143) _ (List.mem_cons_self), cov_chunk chunk143 (hk143) _ (List.mem_cons_of_mem _ (List.mem_cons_self)), cov_chunk chunk143 (hk143) _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self))), cov_chunk chunk143 (hk143) _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self)))), cov_chunk chunk143 (hk143) _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self))))), cov_chunk chunk144 (hk144) _ (List.mem_cons_self), cov_chunk chunk144 (hk144) _ (List.mem_cons_of_mem _ (List.mem_cons_self)), cov_chunk chunk145 (hk145) _ (List.mem_cons_self)⟩)

theorem cov103 : Cov [1] keptF103 [0, 3, 1, 2, 4, 5] (init [462, 1386, 1540] [1]) := by
  have hk146 : ∀ P ∈ kept146, P ∈ keptF103 := fun P hP => by simp [keptF103, hP]
  have hk147 : ∀ P ∈ kept147, P ∈ keptF103 := fun P hP => by simp [keptF103, hP]
  have hk148 : ∀ P ∈ kept148, P ∈ keptF103 := fun P hP => by simp [keptF103, hP]
  have hk149 : ∀ P ∈ kept149, P ∈ keptF103 := fun P hP => by simp [keptF103, hP]
  exact cov_split sp103 (cov_of_forall ⟨cov_chunk chunk146 (hk146) _ (List.mem_cons_self), cov_chunk chunk146 (hk146) _ (List.mem_cons_of_mem _ (List.mem_cons_self)), cov_chunk chunk146 (hk146) _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self))), cov_chunk chunk146 (hk146) _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self)))), cov_chunk chunk147 (hk147) _ (List.mem_cons_self), cov_chunk chunk147 (hk147) _ (List.mem_cons_of_mem _ (List.mem_cons_self)), cov_split sp103_6 (cov_of_forall ⟨cov_chunk chunk148 (hk148) _ (List.mem_cons_self), cov_chunk chunk148 (hk148) _ (List.mem_cons_of_mem _ (List.mem_cons_self)), cov_chunk chunk148 (hk148) _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self))), cov_chunk chunk148 (hk148) _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self)))), cov_chunk chunk148 (hk148) _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self))))), cov_chunk chunk148 (hk148) _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self)))))), cov_chunk chunk148 (hk148) _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self))))))), cov_chunk chunk148 (hk148) _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self)))))))), cov_chunk chunk148 (hk148) _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self))))))))), cov_chunk chunk148 (hk148) _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self)))))))))), cov_chunk chunk148 (hk148) _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self))))))))))), cov_chunk chunk148 (hk148) _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self)))))))))))), cov_chunk chunk149 (hk149) _ (List.mem_cons_self), cov_chunk chunk149 (hk149) _ (List.mem_cons_of_mem _ (List.mem_cons_self)), cov_chunk chunk149 (hk149) _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self))), cov_chunk chunk149 (hk149) _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self)))), cov_chunk chunk149 (hk149) _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self))))), cov_chunk chunk149 (hk149) _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self))))))⟩)⟩)

theorem cov104 : Cov [0] keptF104 [0, 3, 1, 2, 4, 5] (init [660, 770, 1320, 1980] [0]) := by
  have hk150 : ∀ P ∈ kept150, P ∈ keptF104 := fun P hP => by simp [keptF104, hP]
  have hk151 : ∀ P ∈ kept151, P ∈ keptF104 := fun P hP => by simp [keptF104, hP]
  have hk152 : ∀ P ∈ kept152, P ∈ keptF104 := fun P hP => by simp [keptF104, hP]
  have hk153 : ∀ P ∈ kept153, P ∈ keptF104 := fun P hP => by simp [keptF104, hP]
  exact cov_split sp104 (cov_of_forall ⟨cov_chunk chunk150 (hk150) _ (List.mem_cons_self), cov_chunk chunk150 (hk150) _ (List.mem_cons_of_mem _ (List.mem_cons_self)), cov_chunk chunk150 (hk150) _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self))), cov_chunk chunk150 (hk150) _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self)))), cov_chunk chunk150 (hk150) _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self))))), cov_chunk chunk151 (hk151) _ (List.mem_cons_self), cov_chunk chunk151 (hk151) _ (List.mem_cons_of_mem _ (List.mem_cons_self)), cov_chunk chunk151 (hk151) _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self))), cov_split sp104_8 (cov_of_forall ⟨cov_chunk chunk152 (hk152) _ (List.mem_cons_self), cov_chunk chunk152 (hk152) _ (List.mem_cons_of_mem _ (List.mem_cons_self)), cov_chunk chunk152 (hk152) _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self))), cov_chunk chunk152 (hk152) _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self)))), cov_chunk chunk152 (hk152) _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self))))), cov_chunk chunk152 (hk152) _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self)))))), cov_chunk chunk152 (hk152) _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self))))))), cov_chunk chunk152 (hk152) _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self)))))))), cov_chunk chunk152 (hk152) _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self))))))))), cov_chunk chunk152 (hk152) _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self)))))))))), cov_chunk chunk152 (hk152) _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self))))))))))), cov_chunk chunk152 (hk152) _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self)))))))))))), cov_chunk chunk152 (hk152) _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self))))))))))))), cov_chunk chunk152 (hk152) _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self)))))))))))))), cov_chunk chunk153 (hk153) _ (List.mem_cons_self)⟩)⟩)

theorem cov105 : Cov [0] keptF105 [0, 3, 1, 2, 4, 5] (init [770, 770, 1155, 2310] [0]) := by
  have hk154 : ∀ P ∈ kept154, P ∈ keptF105 := fun P hP => by simp [keptF105, hP]
  exact cov_chunk chunk154 (hk154) _ (List.mem_cons_self)

theorem cov106 : Cov [1] keptF106 [0, 3, 1, 2, 4, 5] (init [770, 770, 2310] [1]) := by
  have hk155 : ∀ P ∈ kept155, P ∈ keptF106 := fun P hP => by simp [keptF106, hP]
  exact cov_chunk chunk155 (hk155) _ (List.mem_cons_self)

theorem cov107 : Cov [0] keptF107 [0, 3, 1, 2, 4, 5] (init [770, 924, 1078, 2002] [0]) := by
  have hk156 : ∀ P ∈ kept156, P ∈ keptF107 := fun P hP => by simp [keptF107, hP]
  have hk157 : ∀ P ∈ kept157, P ∈ keptF107 := fun P hP => by simp [keptF107, hP]
  have hk158 : ∀ P ∈ kept158, P ∈ keptF107 := fun P hP => by simp [keptF107, hP]
  have hk159 : ∀ P ∈ kept159, P ∈ keptF107 := fun P hP => by simp [keptF107, hP]
  exact cov_split sp107 (cov_of_forall ⟨cov_chunk chunk156 (hk156) _ (List.mem_cons_self), cov_chunk chunk156 (hk156) _ (List.mem_cons_of_mem _ (List.mem_cons_self)), cov_chunk chunk156 (hk156) _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self))), cov_chunk chunk156 (hk156) _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self)))), cov_chunk chunk156 (hk156) _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self))))), cov_chunk chunk156 (hk156) _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self)))))), cov_chunk chunk157 (hk157) _ (List.mem_cons_self), cov_chunk chunk157 (hk157) _ (List.mem_cons_of_mem _ (List.mem_cons_self)), cov_split sp107_8 (cov_of_forall ⟨cov_chunk chunk158 (hk158) _ (List.mem_cons_self), cov_chunk chunk158 (hk158) _ (List.mem_cons_of_mem _ (List.mem_cons_self)), cov_chunk chunk158 (hk158) _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self))), cov_chunk chunk158 (hk158) _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self)))), cov_chunk chunk158 (hk158) _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self))))), cov_chunk chunk158 (hk158) _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self)))))), cov_chunk chunk158 (hk158) _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self))))))), cov_chunk chunk158 (hk158) _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self)))))))), cov_chunk chunk158 (hk158) _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self))))))))), cov_chunk chunk158 (hk158) _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self)))))))))), cov_chunk chunk159 (hk159) _ (List.mem_cons_self), cov_chunk chunk159 (hk159) _ (List.mem_cons_of_mem _ (List.mem_cons_self)), cov_chunk chunk159 (hk159) _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self)))⟩)⟩)

theorem cov108 : Cov [0] keptF108 [0, 3, 1, 2, 4, 5] (init [770, 924, 1155, 1848] [0]) := by
  have hk160 : ∀ P ∈ kept160, P ∈ keptF108 := fun P hP => by simp [keptF108, hP]
  have hk161 : ∀ P ∈ kept161, P ∈ keptF108 := fun P hP => by simp [keptF108, hP]
  have hk162 : ∀ P ∈ kept162, P ∈ keptF108 := fun P hP => by simp [keptF108, hP]
  exact cov_split sp108 (cov_of_forall ⟨cov_chunk chunk160 (hk160) _ (List.mem_cons_self), cov_chunk chunk160 (hk160) _ (List.mem_cons_of_mem _ (List.mem_cons_self)), cov_chunk chunk160 (hk160) _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self))), cov_chunk chunk160 (hk160) _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self)))), cov_chunk chunk160 (hk160) _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self))))), cov_chunk chunk160 (hk160) _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self)))))), cov_chunk chunk161 (hk161) _ (List.mem_cons_self), cov_chunk chunk162 (hk162) _ (List.mem_cons_self)⟩)

theorem cov109 : Cov [1] keptF109 [0, 3, 1, 2, 4, 5] (init [770, 924, 1848] [1]) := by
  have hk163 : ∀ P ∈ kept163, P ∈ keptF109 := fun P hP => by simp [keptF109, hP]
  have hk164 : ∀ P ∈ kept164, P ∈ keptF109 := fun P hP => by simp [keptF109, hP]
  have hk165 : ∀ P ∈ kept165, P ∈ keptF109 := fun P hP => by simp [keptF109, hP]
  have hk166 : ∀ P ∈ kept166, P ∈ keptF109 := fun P hP => by simp [keptF109, hP]
  exact cov_split sp109 (cov_of_forall ⟨cov_chunk chunk163 (hk163) _ (List.mem_cons_self), cov_chunk chunk163 (hk163) _ (List.mem_cons_of_mem _ (List.mem_cons_self)), cov_chunk chunk163 (hk163) _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self))), cov_chunk chunk163 (hk163) _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self)))), cov_chunk chunk163 (hk163) _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self))))), cov_chunk chunk164 (hk164) _ (List.mem_cons_self), cov_split sp109_6 (cov_of_forall ⟨cov_chunk chunk165 (hk165) _ (List.mem_cons_self), cov_chunk chunk165 (hk165) _ (List.mem_cons_of_mem _ (List.mem_cons_self)), cov_chunk chunk165 (hk165) _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self))), cov_chunk chunk165 (hk165) _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self)))), cov_chunk chunk165 (hk165) _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self))))), cov_chunk chunk165 (hk165) _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self)))))), cov_chunk chunk165 (hk165) _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self))))))), cov_chunk chunk165 (hk165) _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self)))))))), cov_chunk chunk166 (hk166) _ (List.mem_cons_self), cov_chunk chunk166 (hk166) _ (List.mem_cons_of_mem _ (List.mem_cons_self)), cov_chunk chunk166 (hk166) _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self))), cov_chunk chunk166 (hk166) _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self)))), cov_chunk chunk166 (hk166) _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self))))), cov_chunk chunk166 (hk166) _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self)))))), cov_chunk chunk166 (hk166) _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self))))))), cov_chunk chunk166 (hk166) _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self))))))))⟩)⟩)

theorem cov110 : Cov [2] keptF110 [0, 3, 1, 2, 4, 5] (init [1155] [2]) := by
  have hk167 : ∀ P ∈ kept167, P ∈ keptF110 := fun P hP => by simp [keptF110, hP]
  have hk168 : ∀ P ∈ kept168, P ∈ keptF110 := fun P hP => by simp [keptF110, hP]
  have hk169 : ∀ P ∈ kept169, P ∈ keptF110 := fun P hP => by simp [keptF110, hP]
  exact cov_split sp110 (cov_of_forall ⟨cov_chunk chunk167 (hk167) _ (List.mem_cons_self), cov_split sp110_1 (cov_of_forall ⟨cov_chunk chunk168 (hk168) _ (List.mem_cons_self), cov_chunk chunk168 (hk168) _ (List.mem_cons_of_mem _ (List.mem_cons_self)), cov_chunk chunk168 (hk168) _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self))), cov_chunk chunk168 (hk168) _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self)))), cov_chunk chunk168 (hk168) _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self))))), cov_chunk chunk168 (hk168) _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self)))))), cov_chunk chunk168 (hk168) _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self))))))), cov_chunk chunk168 (hk168) _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self)))))))), cov_chunk chunk168 (hk168) _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self))))))))), cov_chunk chunk168 (hk168) _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self)))))))))), cov_chunk chunk168 (hk168) _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self))))))))))), cov_chunk chunk168 (hk168) _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self)))))))))))), cov_chunk chunk169 (hk169) _ (List.mem_cons_self), cov_chunk chunk169 (hk169) _ (List.mem_cons_of_mem _ (List.mem_cons_self)), cov_chunk chunk169 (hk169) _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self))), cov_chunk chunk169 (hk169) _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self)))), cov_chunk chunk169 (hk169) _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self))))), cov_chunk chunk169 (hk169) _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self))))))⟩)⟩)

theorem cov111 : Cov [1] keptF111 [0, 3, 1, 2, 4, 5] (init [1155, 1155, 1155] [1]) := by
  have hk170 : ∀ P ∈ kept170, P ∈ keptF111 := fun P hP => by simp [keptF111, hP]
  exact cov_chunk chunk170 (hk170) _ (List.mem_cons_self)

theorem cov112 : Cov [0] keptF112 [0, 3, 1, 2, 4, 5] (init [1155, 1155, 1155, 1155] [0]) := by
  have hk171 : ∀ P ∈ kept171, P ∈ keptF112 := fun P hP => by simp [keptF112, hP]
  exact cov_chunk chunk171 (hk171) _ (List.mem_cons_self)

theorem cov113 : Cov [1, 1] keptF113 [0, 3, 1, 2, 4, 5] (init [] [1, 1]) := by
  have hk172 : ∀ P ∈ kept172, P ∈ keptF113 := fun P hP => by simp [keptF113, hP]
  have hk173 : ∀ P ∈ kept173, P ∈ keptF113 := fun P hP => by simp [keptF113, hP]
  have hk174 : ∀ P ∈ kept174, P ∈ keptF113 := fun P hP => by simp [keptF113, hP]
  have hk175 : ∀ P ∈ kept175, P ∈ keptF113 := fun P hP => by simp [keptF113, hP]
  exact cov_split sp113 (cov_of_forall ⟨cov_split sp113_0 (cov_of_forall ⟨cov_chunk chunk172 (hk172) _ (List.mem_cons_self), cov_chunk chunk172 (hk172) _ (List.mem_cons_of_mem _ (List.mem_cons_self)), cov_chunk chunk172 (hk172) _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self))), cov_chunk chunk172 (hk172) _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self)))), cov_chunk chunk172 (hk172) _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self))))), cov_chunk chunk172 (hk172) _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self)))))), cov_chunk chunk172 (hk172) _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self))))))), cov_chunk chunk172 (hk172) _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self)))))))), cov_chunk chunk173 (hk173) _ (List.mem_cons_self)⟩), cov_split sp113_1 (cov_of_forall ⟨cov_chunk chunk174 (hk174) _ (List.mem_cons_self), cov_chunk chunk174 (hk174) _ (List.mem_cons_of_mem _ (List.mem_cons_self)), cov_chunk chunk174 (hk174) _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self))), cov_chunk chunk174 (hk174) _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self)))), cov_chunk chunk174 (hk174) _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self))))), cov_chunk chunk174 (hk174) _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self)))))), cov_chunk chunk174 (hk174) _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self))))))), cov_chunk chunk174 (hk174) _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self)))))))), cov_chunk chunk175 (hk175) _ (List.mem_cons_self)⟩)⟩)

theorem cov114 : Cov [0, 0] keptF114 [0, 3, 1, 2, 4, 5] (init [0, 2310] [0, 0]) := by
  have hk176 : ∀ P ∈ kept176, P ∈ keptF114 := fun P hP => by simp [keptF114, hP]
  exact cov_chunk chunk176 (hk176) _ (List.mem_cons_self)

theorem cov115 : Cov [0, 1] keptF115 [0, 3, 1, 2, 4, 5] (init [1155] [0, 1]) := by
  have hk177 : ∀ P ∈ kept177, P ∈ keptF115 := fun P hP => by simp [keptF115, hP]
  have hk178 : ∀ P ∈ kept178, P ∈ keptF115 := fun P hP => by simp [keptF115, hP]
  exact cov_split sp115 (cov_of_forall ⟨cov_chunk chunk177 (hk177) _ (List.mem_cons_self), cov_chunk chunk177 (hk177) _ (List.mem_cons_of_mem _ (List.mem_cons_self)), cov_chunk chunk178 (hk178) _ (List.mem_cons_self)⟩)

theorem cov116 : Cov [0, 0] keptF116 [0, 3, 1, 2, 4, 5] (init [1155, 1155] [0, 0]) := by
  have hk179 : ∀ P ∈ kept179, P ∈ keptF116 := fun P hP => by simp [keptF116, hP]
  exact cov_chunk chunk179 (hk179) _ (List.mem_cons_self)

theorem cov117 : Cov [0, 0, 0] keptF117 [0, 3, 1, 2, 4, 5] (init [] [0, 0, 0]) := by
  have hk180 : ∀ P ∈ kept180, P ∈ keptF117 := fun P hP => by simp [keptF117, hP]
  have hk181 : ∀ P ∈ kept181, P ∈ keptF117 := fun P hP => by simp [keptF117, hP]
  have hk182 : ∀ P ∈ kept182, P ∈ keptF117 := fun P hP => by simp [keptF117, hP]
  exact cov_split sp117 (cov_of_forall ⟨cov_chunk chunk180 (hk180) _ (List.mem_cons_self), cov_chunk chunk181 (hk181) _ (List.mem_cons_self), cov_chunk chunk182 (hk182) _ (List.mem_cons_self)⟩)

theorem cov_all : ForallL (fun x => Cov x.1.2 x.2 [0, 3, 1, 2, 4, 5] (init x.1.1 x.1.2)) keptAll :=
  ⟨cov0, cov1, cov2, cov3, cov4, cov5, cov6, cov7, cov8, cov9, cov10, cov11, cov12, cov13, cov14, cov15, cov16, cov17, cov18, cov19, cov20, cov21, cov22, cov23, cov24, cov25, cov26, cov27, cov28, cov29, cov30, cov31, cov32, cov33, cov34, cov35, cov36, cov37, cov38, cov39, cov40, cov41, cov42, cov43, cov44, cov45, cov46, cov47, cov48, cov49, cov50, cov51, cov52, cov53, cov54, cov55, cov56, cov57, cov58, cov59, cov60, cov61, cov62, cov63, cov64, cov65, cov66, cov67, cov68, cov69, cov70, cov71, cov72, cov73, cov74, cov75, cov76, cov77, cov78, cov79, cov80, cov81, cov82, cov83, cov84, cov85, cov86, cov87, cov88, cov89, cov90, cov91, cov92, cov93, cov94, cov95, cov96, cov97, cov98, cov99, cov100, cov101, cov102, cov103, cov104, cov105, cov106, cov107, cov108, cov109, cov110, cov111, cov112, cov113, cov114, cov115, cov116, cov117, trivial⟩

end PolygonLines.S3
