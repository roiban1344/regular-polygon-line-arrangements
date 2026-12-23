-- Generated from the two Paper XV contribution and coefficient CSVs.
import ElementaryCountCore

namespace ElementaryCountCore

set_option maxRecDepth 50000
set_option maxHeartbeats 0

def interior3Groups : List WeightGroup :=
  [⟨⟨0, 6, 0, 0, 0⟩, List.replicate 2 (-1) ++ List.replicate 6 (1)⟩,
   ⟨⟨0, 12, 0, 0, 0⟩, List.replicate 18 (-3) ++ List.replicate 30 (-2) ++ List.replicate 12 (-1)⟩,
   ⟨⟨0, 18, 0, 0, 0⟩, List.replicate 216 (-1)⟩,
   ⟨⟨0, 24, 0, 0, 0⟩, List.replicate 144 (-1)⟩,
   ⟨⟨0, 30, 0, 0, 0⟩, List.replicate 72 (-1) ++ List.replicate 648 (1)⟩,
   ⟨⟨0, 42, 0, 0, 0⟩, List.replicate 432 (1)⟩,
   ⟨⟨0, 60, 0, 0, 0⟩, List.replicate 1584 (1)⟩,
   ⟨⟨0, 84, 0, 0, 0⟩, List.replicate 576 (1)⟩,
   ⟨⟨0, 90, 0, 0, 0⟩, List.replicate 288 (1)⟩,
   ⟨⟨0, 120, 0, 0, 0⟩, List.replicate 576 (1)⟩,
   ⟨⟨0, 210, 0, 0, 0⟩, List.replicate 288 (1)⟩,
   ⟨⟨1, 2, -630, 0, 0⟩, List.replicate 3 (-1)⟩,
   ⟨⟨1, 2, 0, 630, 0⟩, List.replicate 6 (-1)⟩,
   ⟨⟨1, 6, -1680, -1470, 0⟩, List.replicate 1 (1)⟩,
   ⟨⟨1, 6, -1470, -1260, 0⟩, List.replicate 10 (1)⟩,
   ⟨⟨1, 6, -1260, -1050, 0⟩, List.replicate 1 (1)⟩,
   ⟨⟨1, 6, -1260, -840, 0⟩, List.replicate 4 (1)⟩,
   ⟨⟨1, 6, -1050, -840, 0⟩, List.replicate 9 (1)⟩,
   ⟨⟨1, 6, -840, -420, 0⟩, List.replicate 5 (1)⟩,
   ⟨⟨1, 6, -630, -420, 0⟩, List.replicate 6 (1)⟩,
   ⟨⟨1, 6, -420, -210, 0⟩, List.replicate 2 (1)⟩,
   ⟨⟨1, 6, -420, 0, 0⟩, List.replicate 11 (1)⟩,
   ⟨⟨1, 6, -210, 0, 0⟩, List.replicate 23 (1)⟩,
   ⟨⟨1, 6, 0, 210, 0⟩, List.replicate 37 (1)⟩,
   ⟨⟨1, 6, 0, 420, 0⟩, List.replicate 87 (1)⟩,
   ⟨⟨1, 6, 420, 630, 0⟩, List.replicate 14 (1)⟩,
   ⟨⟨1, 6, 420, 840, 0⟩, List.replicate 21 (1)⟩,
   ⟨⟨1, 6, 840, 1050, 0⟩, List.replicate 16 (1)⟩,
   ⟨⟨1, 6, 840, 1260, 0⟩, List.replicate 16 (1)⟩,
   ⟨⟨1, 6, 1050, 1260, 0⟩, List.replicate 4 (1)⟩,
   ⟨⟨1, 6, 1260, 1470, 0⟩, List.replicate 21 (1)⟩,
   ⟨⟨2, 2, 0, 0, 0⟩, List.replicate 5 (1)⟩]

def interior3Rows : List Pattern :=
  [⟨0, 6, 0, 0, 4⟩,
   ⟨0, 12, 0, 0, -126⟩,
   ⟨0, 18, 0, 0, -216⟩,
   ⟨0, 24, 0, 0, -144⟩,
   ⟨0, 30, 0, 0, 576⟩,
   ⟨0, 42, 0, 0, 432⟩,
   ⟨0, 60, 0, 0, 1584⟩,
   ⟨0, 84, 0, 0, 576⟩,
   ⟨0, 90, 0, 0, 288⟩,
   ⟨0, 120, 0, 0, 576⟩,
   ⟨0, 210, 0, 0, 288⟩,
   ⟨1, 2, -630, 0, -3⟩,
   ⟨1, 2, 0, 630, -6⟩,
   ⟨1, 6, -1680, -1470, 1⟩,
   ⟨1, 6, -1470, -1260, 10⟩,
   ⟨1, 6, -1260, -1050, 1⟩,
   ⟨1, 6, -1260, -840, 4⟩,
   ⟨1, 6, -1050, -840, 9⟩,
   ⟨1, 6, -840, -420, 5⟩,
   ⟨1, 6, -630, -420, 6⟩,
   ⟨1, 6, -420, -210, 2⟩,
   ⟨1, 6, -420, 0, 11⟩,
   ⟨1, 6, -210, 0, 23⟩,
   ⟨1, 6, 0, 210, 37⟩,
   ⟨1, 6, 0, 420, 87⟩,
   ⟨1, 6, 420, 630, 14⟩,
   ⟨1, 6, 420, 840, 21⟩,
   ⟨1, 6, 840, 1050, 16⟩,
   ⟨1, 6, 840, 1260, 16⟩,
   ⟨1, 6, 1050, 1260, 4⟩,
   ⟨1, 6, 1260, 1470, 21⟩,
   ⟨2, 2, 0, 0, 5⟩]

def interior3Target : List Coefficient :=
  [⟨2, 228, -144, 15⟩,
   ⟨4, 108, 0, 0⟩,
   ⟨6, -5088, 864, 0⟩,
   ⟨12, -4752, 0, 0⟩,
   ⟨18, -5184, 0, 0⟩,
   ⟨24, -3456, 0, 0⟩,
   ⟨30, 13824, 0, 0⟩,
   ⟨42, 10368, 0, 0⟩,
   ⟨60, 38016, 0, 0⟩,
   ⟨84, 13824, 0, 0⟩,
   ⟨90, 6912, 0, 0⟩,
   ⟨120, 13824, 0, 0⟩,
   ⟨210, 6912, 0, 0⟩]

theorem interior3_compression :
    interior3Groups.map WeightGroup.compressed = interior3Rows := by decide +kernel

private theorem interior3_block0 :
    checkBlock 2520 60 false interior3Rows interior3Target 0 = true := by
  decide +kernel

private theorem interior3_block1 :
    checkBlock 2520 60 false interior3Rows interior3Target 1 = true := by
  decide +kernel

private theorem interior3_block2 :
    checkBlock 2520 60 false interior3Rows interior3Target 2 = true := by
  decide +kernel

private theorem interior3_block3 :
    checkBlock 2520 60 false interior3Rows interior3Target 3 = true := by
  decide +kernel

private theorem interior3_block4 :
    checkBlock 2520 60 false interior3Rows interior3Target 4 = true := by
  decide +kernel

private theorem interior3_block5 :
    checkBlock 2520 60 false interior3Rows interior3Target 5 = true := by
  decide +kernel

private theorem interior3_block6 :
    checkBlock 2520 60 false interior3Rows interior3Target 6 = true := by
  decide +kernel

private theorem interior3_block7 :
    checkBlock 2520 60 false interior3Rows interior3Target 7 = true := by
  decide +kernel

private theorem interior3_block8 :
    checkBlock 2520 60 false interior3Rows interior3Target 8 = true := by
  decide +kernel

private theorem interior3_block9 :
    checkBlock 2520 60 false interior3Rows interior3Target 9 = true := by
  decide +kernel

private theorem interior3_block10 :
    checkBlock 2520 60 false interior3Rows interior3Target 10 = true := by
  decide +kernel

private theorem interior3_block11 :
    checkBlock 2520 60 false interior3Rows interior3Target 11 = true := by
  decide +kernel

private theorem interior3_block12 :
    checkBlock 2520 60 false interior3Rows interior3Target 12 = true := by
  decide +kernel

private theorem interior3_block13 :
    checkBlock 2520 60 false interior3Rows interior3Target 13 = true := by
  decide +kernel

private theorem interior3_block14 :
    checkBlock 2520 60 false interior3Rows interior3Target 14 = true := by
  decide +kernel

private theorem interior3_block15 :
    checkBlock 2520 60 false interior3Rows interior3Target 15 = true := by
  decide +kernel

private theorem interior3_block16 :
    checkBlock 2520 60 false interior3Rows interior3Target 16 = true := by
  decide +kernel

private theorem interior3_block17 :
    checkBlock 2520 60 false interior3Rows interior3Target 17 = true := by
  decide +kernel

private theorem interior3_block18 :
    checkBlock 2520 60 false interior3Rows interior3Target 18 = true := by
  decide +kernel

private theorem interior3_block19 :
    checkBlock 2520 60 false interior3Rows interior3Target 19 = true := by
  decide +kernel

private theorem interior3_block20 :
    checkBlock 2520 60 false interior3Rows interior3Target 20 = true := by
  decide +kernel

private theorem interior3_block21 :
    checkBlock 2520 60 false interior3Rows interior3Target 21 = true := by
  decide +kernel

private theorem interior3_block22 :
    checkBlock 2520 60 false interior3Rows interior3Target 22 = true := by
  decide +kernel

private theorem interior3_block23 :
    checkBlock 2520 60 false interior3Rows interior3Target 23 = true := by
  decide +kernel

private theorem interior3_block24 :
    checkBlock 2520 60 false interior3Rows interior3Target 24 = true := by
  decide +kernel

private theorem interior3_block25 :
    checkBlock 2520 60 false interior3Rows interior3Target 25 = true := by
  decide +kernel

private theorem interior3_block26 :
    checkBlock 2520 60 false interior3Rows interior3Target 26 = true := by
  decide +kernel

private theorem interior3_block27 :
    checkBlock 2520 60 false interior3Rows interior3Target 27 = true := by
  decide +kernel

private theorem interior3_block28 :
    checkBlock 2520 60 false interior3Rows interior3Target 28 = true := by
  decide +kernel

private theorem interior3_block29 :
    checkBlock 2520 60 false interior3Rows interior3Target 29 = true := by
  decide +kernel

private theorem interior3_block30 :
    checkBlock 2520 60 false interior3Rows interior3Target 30 = true := by
  decide +kernel

private theorem interior3_block31 :
    checkBlock 2520 60 false interior3Rows interior3Target 31 = true := by
  decide +kernel

private theorem interior3_block32 :
    checkBlock 2520 60 false interior3Rows interior3Target 32 = true := by
  decide +kernel

private theorem interior3_block33 :
    checkBlock 2520 60 false interior3Rows interior3Target 33 = true := by
  decide +kernel

private theorem interior3_block34 :
    checkBlock 2520 60 false interior3Rows interior3Target 34 = true := by
  decide +kernel

private theorem interior3_block35 :
    checkBlock 2520 60 false interior3Rows interior3Target 35 = true := by
  decide +kernel

private theorem interior3_block36 :
    checkBlock 2520 60 false interior3Rows interior3Target 36 = true := by
  decide +kernel

private theorem interior3_block37 :
    checkBlock 2520 60 false interior3Rows interior3Target 37 = true := by
  decide +kernel

private theorem interior3_block38 :
    checkBlock 2520 60 false interior3Rows interior3Target 38 = true := by
  decide +kernel

private theorem interior3_block39 :
    checkBlock 2520 60 false interior3Rows interior3Target 39 = true := by
  decide +kernel

private theorem interior3_block40 :
    checkBlock 2520 60 false interior3Rows interior3Target 40 = true := by
  decide +kernel

private theorem interior3_block41 :
    checkBlock 2520 60 false interior3Rows interior3Target 41 = true := by
  decide +kernel

theorem interior3_checked :
    checkCertificate 2520 false interior3Rows interior3Target = true := by
  apply certificate_from_blocks (B := 60) (by decide) (by decide) _ _ _
  · decide +kernel
  · decide +kernel
  · intro k hk
    change k < 42 at hk
    interval_cases k
    · exact interior3_block0
    · exact interior3_block1
    · exact interior3_block2
    · exact interior3_block3
    · exact interior3_block4
    · exact interior3_block5
    · exact interior3_block6
    · exact interior3_block7
    · exact interior3_block8
    · exact interior3_block9
    · exact interior3_block10
    · exact interior3_block11
    · exact interior3_block12
    · exact interior3_block13
    · exact interior3_block14
    · exact interior3_block15
    · exact interior3_block16
    · exact interior3_block17
    · exact interior3_block18
    · exact interior3_block19
    · exact interior3_block20
    · exact interior3_block21
    · exact interior3_block22
    · exact interior3_block23
    · exact interior3_block24
    · exact interior3_block25
    · exact interior3_block26
    · exact interior3_block27
    · exact interior3_block28
    · exact interior3_block29
    · exact interior3_block30
    · exact interior3_block31
    · exact interior3_block32
    · exact interior3_block33
    · exact interior3_block34
    · exact interior3_block35
    · exact interior3_block36
    · exact interior3_block37
    · exact interior3_block38
    · exact interior3_block39
    · exact interior3_block40
    · exact interior3_block41

theorem interior3_count (n : ℤ) :
    patternSum 2520 (interior3Groups.flatMap WeightGroup.expanded) n =
      targetSum interior3Target n := by
  rw [compression_sound,interior3_compression]
  exact certificate_sound (by decide : 0 < 2520) (by decide) _ _ _ interior3_checked n (by simp)

def interior4Groups : List WeightGroup :=
  [⟨⟨0, 12, 0, 0, 0⟩, List.replicate 8 (-3) ++ List.replicate 8 (-1)⟩,
   ⟨⟨0, 18, 0, 0, 0⟩, List.replicate 32 (-1)⟩,
   ⟨⟨0, 24, 0, 0, 0⟩, List.replicate 40 (-1)⟩,
   ⟨⟨0, 30, 0, 0, 0⟩, List.replicate 760 (1)⟩,
   ⟨⟨0, 42, 0, 0, 0⟩, List.replicate 208 (1)⟩,
   ⟨⟨0, 60, 0, 0, 0⟩, List.replicate 912 (1)⟩,
   ⟨⟨0, 84, 0, 0, 0⟩, List.replicate 192 (1)⟩,
   ⟨⟨0, 120, 0, 0, 0⟩, List.replicate 192 (1)⟩,
   ⟨⟨1, 6, -1470, -1260, 0⟩, List.replicate 1 (1)⟩,
   ⟨⟨1, 6, -1260, -1050, 0⟩, List.replicate 1 (1)⟩,
   ⟨⟨1, 6, -1050, -840, 0⟩, List.replicate 2 (1)⟩,
   ⟨⟨1, 6, -945, -840, 0⟩, List.replicate 1 (1)⟩,
   ⟨⟨1, 6, -840, -630, 0⟩, List.replicate 3 (1)⟩,
   ⟨⟨1, 6, -840, -420, 0⟩, List.replicate 2 (1)⟩,
   ⟨⟨1, 6, -630, -525, 0⟩, List.replicate 3 (1)⟩,
   ⟨⟨1, 6, -630, -420, 0⟩, List.replicate 3 (1)⟩,
   ⟨⟨1, 6, -525, -420, 0⟩, List.replicate 1 (1)⟩,
   ⟨⟨1, 6, -420, -210, 0⟩, List.replicate 6 (1)⟩,
   ⟨⟨1, 6, -420, 0, 0⟩, List.replicate 3 (1)⟩,
   ⟨⟨1, 6, -315, -210, 0⟩, List.replicate 2 (1)⟩,
   ⟨⟨1, 6, -210, -105, 0⟩, List.replicate 2 (1)⟩,
   ⟨⟨1, 6, -210, 0, 0⟩, List.replicate 17 (1)⟩,
   ⟨⟨1, 6, -105, 0, 0⟩, List.replicate 3 (1)⟩,
   ⟨⟨1, 6, 0, 105, 0⟩, List.replicate 4 (1)⟩,
   ⟨⟨1, 6, 0, 210, 0⟩, List.replicate 24 (1)⟩,
   ⟨⟨1, 6, 0, 420, 0⟩, List.replicate 30 (1)⟩,
   ⟨⟨1, 6, 105, 210, 0⟩, List.replicate 2 (1)⟩,
   ⟨⟨1, 6, 210, 315, 0⟩, List.replicate 3 (1)⟩,
   ⟨⟨1, 6, 210, 420, 0⟩, List.replicate 7 (1)⟩,
   ⟨⟨1, 6, 420, 525, 0⟩, List.replicate 4 (1)⟩,
   ⟨⟨1, 6, 420, 630, 0⟩, List.replicate 7 (1)⟩,
   ⟨⟨1, 6, 420, 840, 0⟩, List.replicate 5 (1)⟩,
   ⟨⟨1, 6, 525, 630, 0⟩, List.replicate 4 (1)⟩,
   ⟨⟨1, 6, 630, 840, 0⟩, List.replicate 6 (1)⟩,
   ⟨⟨1, 6, 840, 945, 0⟩, List.replicate 3 (1)⟩,
   ⟨⟨1, 6, 840, 1050, 0⟩, List.replicate 2 (1)⟩,
   ⟨⟨1, 6, 1050, 1260, 0⟩, List.replicate 1 (1)⟩]

def interior4Rows : List Pattern :=
  [⟨0, 12, 0, 0, -32⟩,
   ⟨0, 18, 0, 0, -32⟩,
   ⟨0, 24, 0, 0, -40⟩,
   ⟨0, 30, 0, 0, 760⟩,
   ⟨0, 42, 0, 0, 208⟩,
   ⟨0, 60, 0, 0, 912⟩,
   ⟨0, 84, 0, 0, 192⟩,
   ⟨0, 120, 0, 0, 192⟩,
   ⟨1, 6, -1470, -1260, 1⟩,
   ⟨1, 6, -1260, -1050, 1⟩,
   ⟨1, 6, -1050, -840, 2⟩,
   ⟨1, 6, -945, -840, 1⟩,
   ⟨1, 6, -840, -630, 3⟩,
   ⟨1, 6, -840, -420, 2⟩,
   ⟨1, 6, -630, -525, 3⟩,
   ⟨1, 6, -630, -420, 3⟩,
   ⟨1, 6, -525, -420, 1⟩,
   ⟨1, 6, -420, -210, 6⟩,
   ⟨1, 6, -420, 0, 3⟩,
   ⟨1, 6, -315, -210, 2⟩,
   ⟨1, 6, -210, -105, 2⟩,
   ⟨1, 6, -210, 0, 17⟩,
   ⟨1, 6, -105, 0, 3⟩,
   ⟨1, 6, 0, 105, 4⟩,
   ⟨1, 6, 0, 210, 24⟩,
   ⟨1, 6, 0, 420, 30⟩,
   ⟨1, 6, 105, 210, 2⟩,
   ⟨1, 6, 210, 315, 3⟩,
   ⟨1, 6, 210, 420, 7⟩,
   ⟨1, 6, 420, 525, 4⟩,
   ⟨1, 6, 420, 630, 7⟩,
   ⟨1, 6, 420, 840, 5⟩,
   ⟨1, 6, 525, 630, 4⟩,
   ⟨1, 6, 630, 840, 6⟩,
   ⟨1, 6, 840, 945, 3⟩,
   ⟨1, 6, 840, 1050, 2⟩,
   ⟨1, 6, 1050, 1260, 1⟩]

def interior4Target : List Coefficient :=
  [⟨6, -2112, 352, 0⟩,
   ⟨12, -1920, 0, 0⟩,
   ⟨18, -768, 0, 0⟩,
   ⟨24, -1344, 0, 0⟩,
   ⟨30, 18240, 0, 0⟩,
   ⟨42, 4992, 0, 0⟩,
   ⟨60, 21888, 0, 0⟩,
   ⟨84, 4608, 0, 0⟩,
   ⟨120, 4608, 0, 0⟩]

theorem interior4_compression :
    interior4Groups.map WeightGroup.compressed = interior4Rows := by decide +kernel

private theorem interior4_block0 :
    checkBlock 2520 60 false interior4Rows interior4Target 0 = true := by
  decide +kernel

private theorem interior4_block1 :
    checkBlock 2520 60 false interior4Rows interior4Target 1 = true := by
  decide +kernel

private theorem interior4_block2 :
    checkBlock 2520 60 false interior4Rows interior4Target 2 = true := by
  decide +kernel

private theorem interior4_block3 :
    checkBlock 2520 60 false interior4Rows interior4Target 3 = true := by
  decide +kernel

private theorem interior4_block4 :
    checkBlock 2520 60 false interior4Rows interior4Target 4 = true := by
  decide +kernel

private theorem interior4_block5 :
    checkBlock 2520 60 false interior4Rows interior4Target 5 = true := by
  decide +kernel

private theorem interior4_block6 :
    checkBlock 2520 60 false interior4Rows interior4Target 6 = true := by
  decide +kernel

private theorem interior4_block7 :
    checkBlock 2520 60 false interior4Rows interior4Target 7 = true := by
  decide +kernel

private theorem interior4_block8 :
    checkBlock 2520 60 false interior4Rows interior4Target 8 = true := by
  decide +kernel

private theorem interior4_block9 :
    checkBlock 2520 60 false interior4Rows interior4Target 9 = true := by
  decide +kernel

private theorem interior4_block10 :
    checkBlock 2520 60 false interior4Rows interior4Target 10 = true := by
  decide +kernel

private theorem interior4_block11 :
    checkBlock 2520 60 false interior4Rows interior4Target 11 = true := by
  decide +kernel

private theorem interior4_block12 :
    checkBlock 2520 60 false interior4Rows interior4Target 12 = true := by
  decide +kernel

private theorem interior4_block13 :
    checkBlock 2520 60 false interior4Rows interior4Target 13 = true := by
  decide +kernel

private theorem interior4_block14 :
    checkBlock 2520 60 false interior4Rows interior4Target 14 = true := by
  decide +kernel

private theorem interior4_block15 :
    checkBlock 2520 60 false interior4Rows interior4Target 15 = true := by
  decide +kernel

private theorem interior4_block16 :
    checkBlock 2520 60 false interior4Rows interior4Target 16 = true := by
  decide +kernel

private theorem interior4_block17 :
    checkBlock 2520 60 false interior4Rows interior4Target 17 = true := by
  decide +kernel

private theorem interior4_block18 :
    checkBlock 2520 60 false interior4Rows interior4Target 18 = true := by
  decide +kernel

private theorem interior4_block19 :
    checkBlock 2520 60 false interior4Rows interior4Target 19 = true := by
  decide +kernel

private theorem interior4_block20 :
    checkBlock 2520 60 false interior4Rows interior4Target 20 = true := by
  decide +kernel

private theorem interior4_block21 :
    checkBlock 2520 60 false interior4Rows interior4Target 21 = true := by
  decide +kernel

private theorem interior4_block22 :
    checkBlock 2520 60 false interior4Rows interior4Target 22 = true := by
  decide +kernel

private theorem interior4_block23 :
    checkBlock 2520 60 false interior4Rows interior4Target 23 = true := by
  decide +kernel

private theorem interior4_block24 :
    checkBlock 2520 60 false interior4Rows interior4Target 24 = true := by
  decide +kernel

private theorem interior4_block25 :
    checkBlock 2520 60 false interior4Rows interior4Target 25 = true := by
  decide +kernel

private theorem interior4_block26 :
    checkBlock 2520 60 false interior4Rows interior4Target 26 = true := by
  decide +kernel

private theorem interior4_block27 :
    checkBlock 2520 60 false interior4Rows interior4Target 27 = true := by
  decide +kernel

private theorem interior4_block28 :
    checkBlock 2520 60 false interior4Rows interior4Target 28 = true := by
  decide +kernel

private theorem interior4_block29 :
    checkBlock 2520 60 false interior4Rows interior4Target 29 = true := by
  decide +kernel

private theorem interior4_block30 :
    checkBlock 2520 60 false interior4Rows interior4Target 30 = true := by
  decide +kernel

private theorem interior4_block31 :
    checkBlock 2520 60 false interior4Rows interior4Target 31 = true := by
  decide +kernel

private theorem interior4_block32 :
    checkBlock 2520 60 false interior4Rows interior4Target 32 = true := by
  decide +kernel

private theorem interior4_block33 :
    checkBlock 2520 60 false interior4Rows interior4Target 33 = true := by
  decide +kernel

private theorem interior4_block34 :
    checkBlock 2520 60 false interior4Rows interior4Target 34 = true := by
  decide +kernel

private theorem interior4_block35 :
    checkBlock 2520 60 false interior4Rows interior4Target 35 = true := by
  decide +kernel

private theorem interior4_block36 :
    checkBlock 2520 60 false interior4Rows interior4Target 36 = true := by
  decide +kernel

private theorem interior4_block37 :
    checkBlock 2520 60 false interior4Rows interior4Target 37 = true := by
  decide +kernel

private theorem interior4_block38 :
    checkBlock 2520 60 false interior4Rows interior4Target 38 = true := by
  decide +kernel

private theorem interior4_block39 :
    checkBlock 2520 60 false interior4Rows interior4Target 39 = true := by
  decide +kernel

private theorem interior4_block40 :
    checkBlock 2520 60 false interior4Rows interior4Target 40 = true := by
  decide +kernel

private theorem interior4_block41 :
    checkBlock 2520 60 false interior4Rows interior4Target 41 = true := by
  decide +kernel

theorem interior4_checked :
    checkCertificate 2520 false interior4Rows interior4Target = true := by
  apply certificate_from_blocks (B := 60) (by decide) (by decide) _ _ _
  · decide +kernel
  · decide +kernel
  · intro k hk
    change k < 42 at hk
    interval_cases k
    · exact interior4_block0
    · exact interior4_block1
    · exact interior4_block2
    · exact interior4_block3
    · exact interior4_block4
    · exact interior4_block5
    · exact interior4_block6
    · exact interior4_block7
    · exact interior4_block8
    · exact interior4_block9
    · exact interior4_block10
    · exact interior4_block11
    · exact interior4_block12
    · exact interior4_block13
    · exact interior4_block14
    · exact interior4_block15
    · exact interior4_block16
    · exact interior4_block17
    · exact interior4_block18
    · exact interior4_block19
    · exact interior4_block20
    · exact interior4_block21
    · exact interior4_block22
    · exact interior4_block23
    · exact interior4_block24
    · exact interior4_block25
    · exact interior4_block26
    · exact interior4_block27
    · exact interior4_block28
    · exact interior4_block29
    · exact interior4_block30
    · exact interior4_block31
    · exact interior4_block32
    · exact interior4_block33
    · exact interior4_block34
    · exact interior4_block35
    · exact interior4_block36
    · exact interior4_block37
    · exact interior4_block38
    · exact interior4_block39
    · exact interior4_block40
    · exact interior4_block41

theorem interior4_count (n : ℤ) :
    patternSum 2520 (interior4Groups.flatMap WeightGroup.expanded) n =
      targetSum interior4Target n := by
  rw [compression_sound,interior4_compression]
  exact certificate_sound (by decide : 0 < 2520) (by decide) _ _ _ interior4_checked n (by simp)

def interior5Groups : List WeightGroup :=
  [⟨⟨0, 24, 0, 0, 0⟩, List.replicate 10 (-1)⟩,
   ⟨⟨0, 30, 0, 0, 0⟩, List.replicate 450 (1)⟩,
   ⟨⟨0, 42, 0, 0, 0⟩, List.replicate 40 (1)⟩,
   ⟨⟨0, 60, 0, 0, 0⟩, List.replicate 600 (1)⟩,
   ⟨⟨0, 84, 0, 0, 0⟩, List.replicate 60 (1)⟩,
   ⟨⟨0, 120, 0, 0, 0⟩, List.replicate 60 (1)⟩,
   ⟨⟨1, 6, -210, -175, 0⟩, List.replicate 2 (1)⟩,
   ⟨⟨1, 6, -175, -140, 0⟩, List.replicate 1 (1)⟩,
   ⟨⟨1, 6, -140, -70, 0⟩, List.replicate 4 (1)⟩,
   ⟨⟨1, 6, -105, -70, 0⟩, List.replicate 1 (1)⟩,
   ⟨⟨1, 6, -70, -35, 0⟩, List.replicate 2 (1)⟩,
   ⟨⟨1, 6, -70, 0, 0⟩, List.replicate 6 (1)⟩,
   ⟨⟨1, 6, -35, 0, 0⟩, List.replicate 2 (1)⟩,
   ⟨⟨1, 6, 0, 35, 0⟩, List.replicate 3 (1)⟩,
   ⟨⟨1, 6, 0, 70, 0⟩, List.replicate 6 (1)⟩,
   ⟨⟨1, 6, 35, 70, 0⟩, List.replicate 2 (1)⟩,
   ⟨⟨1, 6, 70, 140, 0⟩, List.replicate 4 (1)⟩,
   ⟨⟨1, 6, 140, 175, 0⟩, List.replicate 4 (1)⟩,
   ⟨⟨1, 6, 175, 210, 0⟩, List.replicate 3 (1)⟩]

def interior5Rows : List Pattern :=
  [⟨0, 24, 0, 0, -10⟩,
   ⟨0, 30, 0, 0, 450⟩,
   ⟨0, 42, 0, 0, 40⟩,
   ⟨0, 60, 0, 0, 600⟩,
   ⟨0, 84, 0, 0, 60⟩,
   ⟨0, 120, 0, 0, 60⟩,
   ⟨1, 6, -210, -175, 2⟩,
   ⟨1, 6, -175, -140, 1⟩,
   ⟨1, 6, -140, -70, 4⟩,
   ⟨1, 6, -105, -70, 1⟩,
   ⟨1, 6, -70, -35, 2⟩,
   ⟨1, 6, -70, 0, 6⟩,
   ⟨1, 6, -35, 0, 2⟩,
   ⟨1, 6, 0, 35, 3⟩,
   ⟨1, 6, 0, 70, 6⟩,
   ⟨1, 6, 35, 70, 2⟩,
   ⟨1, 6, 70, 140, 4⟩,
   ⟨1, 6, 140, 175, 4⟩,
   ⟨1, 6, 175, 210, 3⟩]

def interior5Target : List Coefficient :=
  [⟨6, -360, 60, 0⟩,
   ⟨12, -360, 0, 0⟩,
   ⟨24, -480, 0, 0⟩,
   ⟨30, 10800, 0, 0⟩,
   ⟨42, 960, 0, 0⟩,
   ⟨60, 14400, 0, 0⟩,
   ⟨84, 1440, 0, 0⟩,
   ⟨120, 1440, 0, 0⟩]

theorem interior5_compression :
    interior5Groups.map WeightGroup.compressed = interior5Rows := by decide +kernel

private theorem interior5_block0 :
    checkBlock 840 60 false interior5Rows interior5Target 0 = true := by
  decide +kernel

private theorem interior5_block1 :
    checkBlock 840 60 false interior5Rows interior5Target 1 = true := by
  decide +kernel

private theorem interior5_block2 :
    checkBlock 840 60 false interior5Rows interior5Target 2 = true := by
  decide +kernel

private theorem interior5_block3 :
    checkBlock 840 60 false interior5Rows interior5Target 3 = true := by
  decide +kernel

private theorem interior5_block4 :
    checkBlock 840 60 false interior5Rows interior5Target 4 = true := by
  decide +kernel

private theorem interior5_block5 :
    checkBlock 840 60 false interior5Rows interior5Target 5 = true := by
  decide +kernel

private theorem interior5_block6 :
    checkBlock 840 60 false interior5Rows interior5Target 6 = true := by
  decide +kernel

private theorem interior5_block7 :
    checkBlock 840 60 false interior5Rows interior5Target 7 = true := by
  decide +kernel

private theorem interior5_block8 :
    checkBlock 840 60 false interior5Rows interior5Target 8 = true := by
  decide +kernel

private theorem interior5_block9 :
    checkBlock 840 60 false interior5Rows interior5Target 9 = true := by
  decide +kernel

private theorem interior5_block10 :
    checkBlock 840 60 false interior5Rows interior5Target 10 = true := by
  decide +kernel

private theorem interior5_block11 :
    checkBlock 840 60 false interior5Rows interior5Target 11 = true := by
  decide +kernel

private theorem interior5_block12 :
    checkBlock 840 60 false interior5Rows interior5Target 12 = true := by
  decide +kernel

private theorem interior5_block13 :
    checkBlock 840 60 false interior5Rows interior5Target 13 = true := by
  decide +kernel

theorem interior5_checked :
    checkCertificate 840 false interior5Rows interior5Target = true := by
  apply certificate_from_blocks (B := 60) (by decide) (by decide) _ _ _
  · decide +kernel
  · decide +kernel
  · intro k hk
    change k < 14 at hk
    interval_cases k
    · exact interior5_block0
    · exact interior5_block1
    · exact interior5_block2
    · exact interior5_block3
    · exact interior5_block4
    · exact interior5_block5
    · exact interior5_block6
    · exact interior5_block7
    · exact interior5_block8
    · exact interior5_block9
    · exact interior5_block10
    · exact interior5_block11
    · exact interior5_block12
    · exact interior5_block13

theorem interior5_count (n : ℤ) :
    patternSum 840 (interior5Groups.flatMap WeightGroup.expanded) n =
      targetSum interior5Target n := by
  rw [compression_sound,interior5_compression]
  exact certificate_sound (by decide : 0 < 840) (by decide) _ _ _ interior5_checked n (by simp)

def interior6Groups : List WeightGroup :=
  [⟨⟨0, 30, 0, 0, 0⟩, List.replicate 132 (1)⟩,
   ⟨⟨0, 60, 0, 0, 0⟩, List.replicate 288 (1)⟩]

def interior6Rows : List Pattern :=
  [⟨0, 30, 0, 0, 132⟩,
   ⟨0, 60, 0, 0, 288⟩]

def interior6Target : List Coefficient :=
  [⟨30, 3168, 0, 0⟩,
   ⟨60, 6912, 0, 0⟩]

theorem interior6_compression :
    interior6Groups.map WeightGroup.compressed = interior6Rows := by decide +kernel

private theorem interior6_block0 :
    checkBlock 60 60 false interior6Rows interior6Target 0 = true := by
  decide +kernel

theorem interior6_checked :
    checkCertificate 60 false interior6Rows interior6Target = true := by
  apply certificate_from_blocks (B := 60) (by decide) (by decide) _ _ _
  · decide +kernel
  · decide +kernel
  · intro k hk
    change k < 1 at hk
    interval_cases k
    · exact interior6_block0

theorem interior6_count (n : ℤ) :
    patternSum 60 (interior6Groups.flatMap WeightGroup.expanded) n =
      targetSum interior6Target n := by
  rw [compression_sound,interior6_compression]
  exact certificate_sound (by decide : 0 < 60) (by decide) _ _ _ interior6_checked n (by simp)

def interior7Groups : List WeightGroup :=
  [⟨⟨0, 30, 0, 0, 0⟩, List.replicate 14 (1)⟩,
   ⟨⟨0, 60, 0, 0, 0⟩, List.replicate 56 (1)⟩]

def interior7Rows : List Pattern :=
  [⟨0, 30, 0, 0, 14⟩,
   ⟨0, 60, 0, 0, 56⟩]

def interior7Target : List Coefficient :=
  [⟨30, 336, 0, 0⟩,
   ⟨60, 1344, 0, 0⟩]

theorem interior7_compression :
    interior7Groups.map WeightGroup.compressed = interior7Rows := by decide +kernel

private theorem interior7_block0 :
    checkBlock 60 60 false interior7Rows interior7Target 0 = true := by
  decide +kernel

theorem interior7_checked :
    checkCertificate 60 false interior7Rows interior7Target = true := by
  apply certificate_from_blocks (B := 60) (by decide) (by decide) _ _ _
  · decide +kernel
  · decide +kernel
  · intro k hk
    change k < 1 at hk
    interval_cases k
    · exact interior7_block0

theorem interior7_count (n : ℤ) :
    patternSum 60 (interior7Groups.flatMap WeightGroup.expanded) n =
      targetSum interior7Target n := by
  rw [compression_sound,interior7_compression]
  exact certificate_sound (by decide : 0 < 60) (by decide) _ _ _ interior7_checked n (by simp)

def exterior3Groups : List WeightGroup :=
  [⟨⟨0, 6, 0, 0, 0⟩, List.replicate 1 (-2)⟩,
   ⟨⟨0, 12, 0, 0, 0⟩, List.replicate 4 (-3) ++ List.replicate 18 (-2)⟩,
   ⟨⟨0, 18, 0, 0, 0⟩, List.replicate 84 (-1)⟩,
   ⟨⟨0, 24, 0, 0, 0⟩, List.replicate 60 (-1)⟩,
   ⟨⟨0, 30, 0, 0, 0⟩, List.replicate 24 (-1) ++ List.replicate 276 (1)⟩,
   ⟨⟨0, 42, 0, 0, 0⟩, List.replicate 216 (1)⟩,
   ⟨⟨0, 60, 0, 0, 0⟩, List.replicate 792 (1)⟩,
   ⟨⟨0, 84, 0, 0, 0⟩, List.replicate 288 (1)⟩,
   ⟨⟨0, 90, 0, 0, 0⟩, List.replicate 144 (1)⟩,
   ⟨⟨0, 120, 0, 0, 0⟩, List.replicate 288 (1)⟩,
   ⟨⟨0, 210, 0, 0, 0⟩, List.replicate 144 (1)⟩,
   ⟨⟨1, 6, -2310, -2240, 0⟩, List.replicate 1 (1)⟩,
   ⟨⟨1, 6, -2100, -1995, 0⟩, List.replicate 1 (1)⟩,
   ⟨⟨1, 6, -1890, -1820, 0⟩, List.replicate 2 (1)⟩,
   ⟨⟨1, 6, -1680, -1540, 0⟩, List.replicate 1 (1)⟩,
   ⟨⟨1, 6, -1680, -1470, 0⟩, List.replicate 1 (1)⟩,
   ⟨⟨1, 6, -1400, -1260, 0⟩, List.replicate 1 (1)⟩,
   ⟨⟨1, 6, -1344, -1260, 0⟩, List.replicate 1 (1)⟩,
   ⟨⟨1, 6, -1260, -1155, 0⟩, List.replicate 1 (1)⟩,
   ⟨⟨1, 6, -1260, -1120, 0⟩, List.replicate 1 (1)⟩,
   ⟨⟨1, 6, -1260, -1092, 0⟩, List.replicate 1 (1)⟩,
   ⟨⟨1, 6, -1260, -980, 0⟩, List.replicate 1 (1)⟩,
   ⟨⟨1, 6, -1176, -1092, 0⟩, List.replicate 1 (1)⟩,
   ⟨⟨1, 6, -1050, -840, 0⟩, List.replicate 1 (1)⟩,
   ⟨⟨1, 6, -980, -840, 0⟩, List.replicate 1 (1)⟩,
   ⟨⟨1, 6, -945, -840, 0⟩, List.replicate 1 (1)⟩,
   ⟨⟨1, 6, -840, -756, 0⟩, List.replicate 2 (1)⟩,
   ⟨⟨1, 6, -840, -735, 0⟩, List.replicate 1 (1)⟩,
   ⟨⟨1, 6, -840, -700, 0⟩, List.replicate 2 (1)⟩,
   ⟨⟨1, 6, -840, -630, 0⟩, List.replicate 3 (1)⟩,
   ⟨⟨1, 6, -840, -560, 0⟩, List.replicate 3 (1)⟩,
   ⟨⟨1, 6, -840, -525, 0⟩, List.replicate 1 (1)⟩,
   ⟨⟨1, 6, -840, -420, 0⟩, List.replicate 1 (1)⟩,
   ⟨⟨1, 6, -700, -525, 0⟩, List.replicate 1 (1)⟩,
   ⟨⟨1, 6, -672, -630, 0⟩, List.replicate 1 (1)⟩,
   ⟨⟨1, 6, -630, -588, 0⟩, List.replicate 1 (1)⟩,
   ⟨⟨1, 6, -630, -560, 0⟩, List.replicate 1 (1)⟩,
   ⟨⟨1, 6, -630, -525, 0⟩, List.replicate 1 (1)⟩,
   ⟨⟨1, 6, -630, -504, 0⟩, List.replicate 1 (1)⟩,
   ⟨⟨1, 6, -630, -420, 0⟩, List.replicate 4 (1)⟩,
   ⟨⟨1, 6, -420, -280, 0⟩, List.replicate 2 (1)⟩,
   ⟨⟨1, 6, -420, -252, 0⟩, List.replicate 1 (1)⟩,
   ⟨⟨1, 6, -420, -210, 0⟩, List.replicate 4 (1)⟩,
   ⟨⟨1, 6, -420, -140, 0⟩, List.replicate 3 (1)⟩,
   ⟨⟨1, 6, -420, -105, 0⟩, List.replicate 1 (1)⟩,
   ⟨⟨1, 6, -420, 0, 0⟩, List.replicate 2 (1)⟩,
   ⟨⟨1, 6, -336, -210, 0⟩, List.replicate 1 (1)⟩,
   ⟨⟨1, 6, -280, 0, 0⟩, List.replicate 1 (1)⟩,
   ⟨⟨1, 6, -210, -105, 0⟩, List.replicate 1 (1)⟩,
   ⟨⟨1, 6, -210, -84, 0⟩, List.replicate 1 (1)⟩,
   ⟨⟨1, 6, -210, 0, 0⟩, List.replicate 5 (1)⟩,
   ⟨⟨1, 6, -168, -84, 0⟩, List.replicate 1 (1)⟩,
   ⟨⟨1, 6, -168, 0, 0⟩, List.replicate 1 (1)⟩,
   ⟨⟨1, 6, -140, -105, 0⟩, List.replicate 1 (1)⟩,
   ⟨⟨1, 6, -140, 0, 0⟩, List.replicate 1 (1)⟩,
   ⟨⟨1, 6, -105, 0, 0⟩, List.replicate 1 (1)⟩,
   ⟨⟨1, 6, 0, 84, 0⟩, List.replicate 6 (1)⟩,
   ⟨⟨1, 6, 0, 105, 0⟩, List.replicate 8 (1)⟩,
   ⟨⟨1, 6, 0, 140, 0⟩, List.replicate 20 (1)⟩,
   ⟨⟨1, 6, 0, 168, 0⟩, List.replicate 3 (1)⟩,
   ⟨⟨1, 6, 0, 210, 0⟩, List.replicate 19 (1)⟩,
   ⟨⟨1, 6, 0, 280, 0⟩, List.replicate 4 (1)⟩,
   ⟨⟨1, 6, 0, 315, 0⟩, List.replicate 4 (1)⟩,
   ⟨⟨1, 6, 0, 420, 0⟩, List.replicate 9 (1)⟩,
   ⟨⟨1, 6, 84, 168, 0⟩, List.replicate 1 (1)⟩,
   ⟨⟨1, 6, 84, 210, 0⟩, List.replicate 1 (1)⟩,
   ⟨⟨1, 6, 105, 140, 0⟩, List.replicate 1 (1)⟩,
   ⟨⟨1, 6, 105, 210, 0⟩, List.replicate 1 (1)⟩,
   ⟨⟨1, 6, 105, 280, 0⟩, List.replicate 1 (1)⟩,
   ⟨⟨1, 6, 105, 420, 0⟩, List.replicate 1 (1)⟩,
   ⟨⟨1, 6, 140, 210, 0⟩, List.replicate 2 (1)⟩,
   ⟨⟨1, 6, 140, 280, 0⟩, List.replicate 2 (1)⟩,
   ⟨⟨1, 6, 140, 315, 0⟩, List.replicate 1 (1)⟩,
   ⟨⟨1, 6, 140, 420, 0⟩, List.replicate 4 (1)⟩,
   ⟨⟨1, 6, 210, 280, 0⟩, List.replicate 1 (1)⟩,
   ⟨⟨1, 6, 210, 315, 0⟩, List.replicate 4 (1)⟩,
   ⟨⟨1, 6, 210, 336, 0⟩, List.replicate 4 (1)⟩,
   ⟨⟨1, 6, 210, 420, 0⟩, List.replicate 10 (1)⟩,
   ⟨⟨1, 6, 210, 630, 0⟩, List.replicate 2 (1)⟩,
   ⟨⟨1, 6, 252, 420, 0⟩, List.replicate 1 (1)⟩,
   ⟨⟨1, 6, 280, 420, 0⟩, List.replicate 2 (1)⟩,
   ⟨⟨1, 6, 420, 525, 0⟩, List.replicate 7 (1)⟩,
   ⟨⟨1, 6, 420, 560, 0⟩, List.replicate 3 (1)⟩,
   ⟨⟨1, 6, 420, 630, 0⟩, List.replicate 5 (1)⟩,
   ⟨⟨1, 6, 420, 700, 0⟩, List.replicate 2 (1)⟩,
   ⟨⟨1, 6, 420, 840, 0⟩, List.replicate 2 (1)⟩,
   ⟨⟨1, 6, 525, 560, 0⟩, List.replicate 1 (1)⟩,
   ⟨⟨1, 6, 525, 630, 0⟩, List.replicate 1 (1)⟩,
   ⟨⟨1, 6, 525, 700, 0⟩, List.replicate 1 (1)⟩,
   ⟨⟨1, 6, 525, 840, 0⟩, List.replicate 1 (1)⟩,
   ⟨⟨1, 6, 560, 630, 0⟩, List.replicate 1 (1)⟩,
   ⟨⟨1, 6, 560, 840, 0⟩, List.replicate 2 (1)⟩,
   ⟨⟨1, 6, 630, 672, 0⟩, List.replicate 3 (1)⟩,
   ⟨⟨1, 6, 630, 840, 0⟩, List.replicate 6 (1)⟩,
   ⟨⟨1, 6, 700, 840, 0⟩, List.replicate 1 (1)⟩,
   ⟨⟨1, 6, 735, 840, 0⟩, List.replicate 1 (1)⟩,
   ⟨⟨1, 6, 756, 840, 0⟩, List.replicate 2 (1)⟩,
   ⟨⟨1, 6, 840, 945, 0⟩, List.replicate 1 (1)⟩,
   ⟨⟨1, 6, 840, 980, 0⟩, List.replicate 6 (1)⟩,
   ⟨⟨1, 6, 840, 1260, 0⟩, List.replicate 2 (1)⟩,
   ⟨⟨1, 6, 980, 1120, 0⟩, List.replicate 2 (1)⟩,
   ⟨⟨1, 6, 1050, 1092, 0⟩, List.replicate 6 (1)⟩,
   ⟨⟨1, 6, 1092, 1176, 0⟩, List.replicate 1 (1)⟩,
   ⟨⟨1, 6, 1092, 1260, 0⟩, List.replicate 1 (1)⟩,
   ⟨⟨1, 6, 1120, 1260, 0⟩, List.replicate 1 (1)⟩,
   ⟨⟨1, 6, 1155, 1260, 0⟩, List.replicate 1 (1)⟩,
   ⟨⟨1, 6, 1260, 1344, 0⟩, List.replicate 1 (1)⟩,
   ⟨⟨1, 6, 1260, 1365, 0⟩, List.replicate 1 (1)⟩,
   ⟨⟨1, 6, 1260, 1400, 0⟩, List.replicate 1 (1)⟩,
   ⟨⟨1, 6, 1260, 1470, 0⟩, List.replicate 5 (1)⟩,
   ⟨⟨1, 6, 1470, 1540, 0⟩, List.replicate 7 (1)⟩,
   ⟨⟨1, 6, 1540, 1575, 0⟩, List.replicate 1 (1)⟩,
   ⟨⟨1, 6, 1540, 1680, 0⟩, List.replicate 1 (1)⟩,
   ⟨⟨1, 6, 1820, 1890, 0⟩, List.replicate 1 (1)⟩,
   ⟨⟨1, 6, 2520, 2730, 0⟩, List.replicate 1 (1)⟩,
   ⟨⟨1, 6, 3528, 3570, 0⟩, List.replicate 1 (1)⟩]

def exterior3Rows : List Pattern :=
  [⟨0, 6, 0, 0, -2⟩,
   ⟨0, 12, 0, 0, -48⟩,
   ⟨0, 18, 0, 0, -84⟩,
   ⟨0, 24, 0, 0, -60⟩,
   ⟨0, 30, 0, 0, 252⟩,
   ⟨0, 42, 0, 0, 216⟩,
   ⟨0, 60, 0, 0, 792⟩,
   ⟨0, 84, 0, 0, 288⟩,
   ⟨0, 90, 0, 0, 144⟩,
   ⟨0, 120, 0, 0, 288⟩,
   ⟨0, 210, 0, 0, 144⟩,
   ⟨1, 6, -2310, -2240, 1⟩,
   ⟨1, 6, -2100, -1995, 1⟩,
   ⟨1, 6, -1890, -1820, 2⟩,
   ⟨1, 6, -1680, -1540, 1⟩,
   ⟨1, 6, -1680, -1470, 1⟩,
   ⟨1, 6, -1400, -1260, 1⟩,
   ⟨1, 6, -1344, -1260, 1⟩,
   ⟨1, 6, -1260, -1155, 1⟩,
   ⟨1, 6, -1260, -1120, 1⟩,
   ⟨1, 6, -1260, -1092, 1⟩,
   ⟨1, 6, -1260, -980, 1⟩,
   ⟨1, 6, -1176, -1092, 1⟩,
   ⟨1, 6, -1050, -840, 1⟩,
   ⟨1, 6, -980, -840, 1⟩,
   ⟨1, 6, -945, -840, 1⟩,
   ⟨1, 6, -840, -756, 2⟩,
   ⟨1, 6, -840, -735, 1⟩,
   ⟨1, 6, -840, -700, 2⟩,
   ⟨1, 6, -840, -630, 3⟩,
   ⟨1, 6, -840, -560, 3⟩,
   ⟨1, 6, -840, -525, 1⟩,
   ⟨1, 6, -840, -420, 1⟩,
   ⟨1, 6, -700, -525, 1⟩,
   ⟨1, 6, -672, -630, 1⟩,
   ⟨1, 6, -630, -588, 1⟩,
   ⟨1, 6, -630, -560, 1⟩,
   ⟨1, 6, -630, -525, 1⟩,
   ⟨1, 6, -630, -504, 1⟩,
   ⟨1, 6, -630, -420, 4⟩,
   ⟨1, 6, -420, -280, 2⟩,
   ⟨1, 6, -420, -252, 1⟩,
   ⟨1, 6, -420, -210, 4⟩,
   ⟨1, 6, -420, -140, 3⟩,
   ⟨1, 6, -420, -105, 1⟩,
   ⟨1, 6, -420, 0, 2⟩,
   ⟨1, 6, -336, -210, 1⟩,
   ⟨1, 6, -280, 0, 1⟩,
   ⟨1, 6, -210, -105, 1⟩,
   ⟨1, 6, -210, -84, 1⟩,
   ⟨1, 6, -210, 0, 5⟩,
   ⟨1, 6, -168, -84, 1⟩,
   ⟨1, 6, -168, 0, 1⟩,
   ⟨1, 6, -140, -105, 1⟩,
   ⟨1, 6, -140, 0, 1⟩,
   ⟨1, 6, -105, 0, 1⟩,
   ⟨1, 6, 0, 84, 6⟩,
   ⟨1, 6, 0, 105, 8⟩,
   ⟨1, 6, 0, 140, 20⟩,
   ⟨1, 6, 0, 168, 3⟩,
   ⟨1, 6, 0, 210, 19⟩,
   ⟨1, 6, 0, 280, 4⟩,
   ⟨1, 6, 0, 315, 4⟩,
   ⟨1, 6, 0, 420, 9⟩,
   ⟨1, 6, 84, 168, 1⟩,
   ⟨1, 6, 84, 210, 1⟩,
   ⟨1, 6, 105, 140, 1⟩,
   ⟨1, 6, 105, 210, 1⟩,
   ⟨1, 6, 105, 280, 1⟩,
   ⟨1, 6, 105, 420, 1⟩,
   ⟨1, 6, 140, 210, 2⟩,
   ⟨1, 6, 140, 280, 2⟩,
   ⟨1, 6, 140, 315, 1⟩,
   ⟨1, 6, 140, 420, 4⟩,
   ⟨1, 6, 210, 280, 1⟩,
   ⟨1, 6, 210, 315, 4⟩,
   ⟨1, 6, 210, 336, 4⟩,
   ⟨1, 6, 210, 420, 10⟩,
   ⟨1, 6, 210, 630, 2⟩,
   ⟨1, 6, 252, 420, 1⟩,
   ⟨1, 6, 280, 420, 2⟩,
   ⟨1, 6, 420, 525, 7⟩,
   ⟨1, 6, 420, 560, 3⟩,
   ⟨1, 6, 420, 630, 5⟩,
   ⟨1, 6, 420, 700, 2⟩,
   ⟨1, 6, 420, 840, 2⟩,
   ⟨1, 6, 525, 560, 1⟩,
   ⟨1, 6, 525, 630, 1⟩,
   ⟨1, 6, 525, 700, 1⟩,
   ⟨1, 6, 525, 840, 1⟩,
   ⟨1, 6, 560, 630, 1⟩,
   ⟨1, 6, 560, 840, 2⟩,
   ⟨1, 6, 630, 672, 3⟩,
   ⟨1, 6, 630, 840, 6⟩,
   ⟨1, 6, 700, 840, 1⟩,
   ⟨1, 6, 735, 840, 1⟩,
   ⟨1, 6, 756, 840, 2⟩,
   ⟨1, 6, 840, 945, 1⟩,
   ⟨1, 6, 840, 980, 6⟩,
   ⟨1, 6, 840, 1260, 2⟩,
   ⟨1, 6, 980, 1120, 2⟩,
   ⟨1, 6, 1050, 1092, 6⟩,
   ⟨1, 6, 1092, 1176, 1⟩,
   ⟨1, 6, 1092, 1260, 1⟩,
   ⟨1, 6, 1120, 1260, 1⟩,
   ⟨1, 6, 1155, 1260, 1⟩,
   ⟨1, 6, 1260, 1344, 1⟩,
   ⟨1, 6, 1260, 1365, 1⟩,
   ⟨1, 6, 1260, 1400, 1⟩,
   ⟨1, 6, 1260, 1470, 5⟩,
   ⟨1, 6, 1470, 1540, 7⟩,
   ⟨1, 6, 1540, 1575, 1⟩,
   ⟨1, 6, 1540, 1680, 1⟩,
   ⟨1, 6, 1820, 1890, 1⟩,
   ⟨1, 6, 2520, 2730, 1⟩,
   ⟨1, 6, 3528, 3570, 1⟩]

def exterior3Target : List Coefficient :=
  [⟨6, -2592, 432, 0⟩,
   ⟨12, -2496, 0, 0⟩,
   ⟨18, -3168, 0, 0⟩,
   ⟨24, -2016, 0, 0⟩,
   ⟨30, 5472, 0, 0⟩,
   ⟨42, 5184, 0, 0⟩,
   ⟨60, 19008, 0, 0⟩,
   ⟨84, 6912, 0, 0⟩,
   ⟨90, 3456, 0, 0⟩,
   ⟨120, 6912, 0, 0⟩,
   ⟨210, 3456, 0, 0⟩]

theorem exterior3_compression :
    exterior3Groups.map WeightGroup.compressed = exterior3Rows := by decide +kernel

private theorem exterior3_block0 :
    checkBlock 2520 60 true exterior3Rows exterior3Target 0 = true := by
  decide +kernel

private theorem exterior3_block1 :
    checkBlock 2520 60 true exterior3Rows exterior3Target 1 = true := by
  decide +kernel

private theorem exterior3_block2 :
    checkBlock 2520 60 true exterior3Rows exterior3Target 2 = true := by
  decide +kernel

private theorem exterior3_block3 :
    checkBlock 2520 60 true exterior3Rows exterior3Target 3 = true := by
  decide +kernel

private theorem exterior3_block4 :
    checkBlock 2520 60 true exterior3Rows exterior3Target 4 = true := by
  decide +kernel

private theorem exterior3_block5 :
    checkBlock 2520 60 true exterior3Rows exterior3Target 5 = true := by
  decide +kernel

private theorem exterior3_block6 :
    checkBlock 2520 60 true exterior3Rows exterior3Target 6 = true := by
  decide +kernel

private theorem exterior3_block7 :
    checkBlock 2520 60 true exterior3Rows exterior3Target 7 = true := by
  decide +kernel

private theorem exterior3_block8 :
    checkBlock 2520 60 true exterior3Rows exterior3Target 8 = true := by
  decide +kernel

private theorem exterior3_block9 :
    checkBlock 2520 60 true exterior3Rows exterior3Target 9 = true := by
  decide +kernel

private theorem exterior3_block10 :
    checkBlock 2520 60 true exterior3Rows exterior3Target 10 = true := by
  decide +kernel

private theorem exterior3_block11 :
    checkBlock 2520 60 true exterior3Rows exterior3Target 11 = true := by
  decide +kernel

private theorem exterior3_block12 :
    checkBlock 2520 60 true exterior3Rows exterior3Target 12 = true := by
  decide +kernel

private theorem exterior3_block13 :
    checkBlock 2520 60 true exterior3Rows exterior3Target 13 = true := by
  decide +kernel

private theorem exterior3_block14 :
    checkBlock 2520 60 true exterior3Rows exterior3Target 14 = true := by
  decide +kernel

private theorem exterior3_block15 :
    checkBlock 2520 60 true exterior3Rows exterior3Target 15 = true := by
  decide +kernel

private theorem exterior3_block16 :
    checkBlock 2520 60 true exterior3Rows exterior3Target 16 = true := by
  decide +kernel

private theorem exterior3_block17 :
    checkBlock 2520 60 true exterior3Rows exterior3Target 17 = true := by
  decide +kernel

private theorem exterior3_block18 :
    checkBlock 2520 60 true exterior3Rows exterior3Target 18 = true := by
  decide +kernel

private theorem exterior3_block19 :
    checkBlock 2520 60 true exterior3Rows exterior3Target 19 = true := by
  decide +kernel

private theorem exterior3_block20 :
    checkBlock 2520 60 true exterior3Rows exterior3Target 20 = true := by
  decide +kernel

private theorem exterior3_block21 :
    checkBlock 2520 60 true exterior3Rows exterior3Target 21 = true := by
  decide +kernel

private theorem exterior3_block22 :
    checkBlock 2520 60 true exterior3Rows exterior3Target 22 = true := by
  decide +kernel

private theorem exterior3_block23 :
    checkBlock 2520 60 true exterior3Rows exterior3Target 23 = true := by
  decide +kernel

private theorem exterior3_block24 :
    checkBlock 2520 60 true exterior3Rows exterior3Target 24 = true := by
  decide +kernel

private theorem exterior3_block25 :
    checkBlock 2520 60 true exterior3Rows exterior3Target 25 = true := by
  decide +kernel

private theorem exterior3_block26 :
    checkBlock 2520 60 true exterior3Rows exterior3Target 26 = true := by
  decide +kernel

private theorem exterior3_block27 :
    checkBlock 2520 60 true exterior3Rows exterior3Target 27 = true := by
  decide +kernel

private theorem exterior3_block28 :
    checkBlock 2520 60 true exterior3Rows exterior3Target 28 = true := by
  decide +kernel

private theorem exterior3_block29 :
    checkBlock 2520 60 true exterior3Rows exterior3Target 29 = true := by
  decide +kernel

private theorem exterior3_block30 :
    checkBlock 2520 60 true exterior3Rows exterior3Target 30 = true := by
  decide +kernel

private theorem exterior3_block31 :
    checkBlock 2520 60 true exterior3Rows exterior3Target 31 = true := by
  decide +kernel

private theorem exterior3_block32 :
    checkBlock 2520 60 true exterior3Rows exterior3Target 32 = true := by
  decide +kernel

private theorem exterior3_block33 :
    checkBlock 2520 60 true exterior3Rows exterior3Target 33 = true := by
  decide +kernel

private theorem exterior3_block34 :
    checkBlock 2520 60 true exterior3Rows exterior3Target 34 = true := by
  decide +kernel

private theorem exterior3_block35 :
    checkBlock 2520 60 true exterior3Rows exterior3Target 35 = true := by
  decide +kernel

private theorem exterior3_block36 :
    checkBlock 2520 60 true exterior3Rows exterior3Target 36 = true := by
  decide +kernel

private theorem exterior3_block37 :
    checkBlock 2520 60 true exterior3Rows exterior3Target 37 = true := by
  decide +kernel

private theorem exterior3_block38 :
    checkBlock 2520 60 true exterior3Rows exterior3Target 38 = true := by
  decide +kernel

private theorem exterior3_block39 :
    checkBlock 2520 60 true exterior3Rows exterior3Target 39 = true := by
  decide +kernel

private theorem exterior3_block40 :
    checkBlock 2520 60 true exterior3Rows exterior3Target 40 = true := by
  decide +kernel

private theorem exterior3_block41 :
    checkBlock 2520 60 true exterior3Rows exterior3Target 41 = true := by
  decide +kernel

theorem exterior3_checked :
    checkCertificate 2520 true exterior3Rows exterior3Target = true := by
  apply certificate_from_blocks (B := 60) (by decide) (by decide) _ _ _
  · decide +kernel
  · decide +kernel
  · intro k hk
    change k < 42 at hk
    interval_cases k
    · exact exterior3_block0
    · exact exterior3_block1
    · exact exterior3_block2
    · exact exterior3_block3
    · exact exterior3_block4
    · exact exterior3_block5
    · exact exterior3_block6
    · exact exterior3_block7
    · exact exterior3_block8
    · exact exterior3_block9
    · exact exterior3_block10
    · exact exterior3_block11
    · exact exterior3_block12
    · exact exterior3_block13
    · exact exterior3_block14
    · exact exterior3_block15
    · exact exterior3_block16
    · exact exterior3_block17
    · exact exterior3_block18
    · exact exterior3_block19
    · exact exterior3_block20
    · exact exterior3_block21
    · exact exterior3_block22
    · exact exterior3_block23
    · exact exterior3_block24
    · exact exterior3_block25
    · exact exterior3_block26
    · exact exterior3_block27
    · exact exterior3_block28
    · exact exterior3_block29
    · exact exterior3_block30
    · exact exterior3_block31
    · exact exterior3_block32
    · exact exterior3_block33
    · exact exterior3_block34
    · exact exterior3_block35
    · exact exterior3_block36
    · exact exterior3_block37
    · exact exterior3_block38
    · exact exterior3_block39
    · exact exterior3_block40
    · exact exterior3_block41

theorem exterior3_count (n : ℤ) (heven : n%2=0) :
    patternSum 2520 (exterior3Groups.flatMap WeightGroup.expanded) n =
      targetSum exterior3Target n := by
  rw [compression_sound,exterior3_compression]
  exact certificate_sound (by decide : 0 < 2520) (by decide) _ _ _ exterior3_checked n (fun _ => heven)

def exterior4Groups : List WeightGroup :=
  [⟨⟨0, 12, 0, 0, 0⟩, List.replicate 2 (-3)⟩,
   ⟨⟨0, 18, 0, 0, 0⟩, List.replicate 4 (-1)⟩,
   ⟨⟨0, 24, 0, 0, 0⟩, List.replicate 8 (-1)⟩,
   ⟨⟨0, 30, 0, 0, 0⟩, List.replicate 218 (1)⟩,
   ⟨⟨0, 42, 0, 0, 0⟩, List.replicate 96 (1)⟩,
   ⟨⟨0, 60, 0, 0, 0⟩, List.replicate 260 (1)⟩,
   ⟨⟨0, 84, 0, 0, 0⟩, List.replicate 48 (1)⟩,
   ⟨⟨0, 120, 0, 0, 0⟩, List.replicate 48 (1)⟩,
   ⟨⟨1, 6, -1260, -1050, 0⟩, List.replicate 1 (1)⟩,
   ⟨⟨1, 6, -840, -700, 0⟩, List.replicate 2 (1)⟩,
   ⟨⟨1, 6, -700, -560, 0⟩, List.replicate 1 (1)⟩,
   ⟨⟨1, 6, -630, -560, 0⟩, List.replicate 1 (1)⟩,
   ⟨⟨1, 6, -630, -525, 0⟩, List.replicate 3 (1)⟩,
   ⟨⟨1, 6, -420, -280, 0⟩, List.replicate 1 (1)⟩,
   ⟨⟨1, 6, -420, -210, 0⟩, List.replicate 2 (1)⟩,
   ⟨⟨1, 6, -420, 0, 0⟩, List.replicate 1 (1)⟩,
   ⟨⟨1, 6, -210, -140, 0⟩, List.replicate 1 (1)⟩,
   ⟨⟨1, 6, -210, -105, 0⟩, List.replicate 2 (1)⟩,
   ⟨⟨1, 6, -210, 0, 0⟩, List.replicate 3 (1)⟩,
   ⟨⟨1, 6, 0, 105, 0⟩, List.replicate 4 (1)⟩,
   ⟨⟨1, 6, 0, 140, 0⟩, List.replicate 5 (1)⟩,
   ⟨⟨1, 6, 0, 210, 0⟩, List.replicate 10 (1)⟩,
   ⟨⟨1, 6, 0, 420, 0⟩, List.replicate 2 (1)⟩,
   ⟨⟨1, 6, 105, 210, 0⟩, List.replicate 1 (1)⟩,
   ⟨⟨1, 6, 140, 210, 0⟩, List.replicate 1 (1)⟩,
   ⟨⟨1, 6, 140, 280, 0⟩, List.replicate 2 (1)⟩,
   ⟨⟨1, 6, 210, 315, 0⟩, List.replicate 1 (1)⟩,
   ⟨⟨1, 6, 210, 420, 0⟩, List.replicate 4 (1)⟩,
   ⟨⟨1, 6, 280, 420, 0⟩, List.replicate 1 (1)⟩,
   ⟨⟨1, 6, 420, 525, 0⟩, List.replicate 3 (1)⟩,
   ⟨⟨1, 6, 420, 560, 0⟩, List.replicate 3 (1)⟩,
   ⟨⟨1, 6, 420, 840, 0⟩, List.replicate 1 (1)⟩,
   ⟨⟨1, 6, 525, 630, 0⟩, List.replicate 1 (1)⟩,
   ⟨⟨1, 6, 560, 630, 0⟩, List.replicate 1 (1)⟩,
   ⟨⟨1, 6, 560, 700, 0⟩, List.replicate 1 (1)⟩,
   ⟨⟨1, 6, 630, 840, 0⟩, List.replicate 3 (1)⟩,
   ⟨⟨1, 6, 840, 945, 0⟩, List.replicate 1 (1)⟩,
   ⟨⟨1, 6, 840, 1050, 0⟩, List.replicate 1 (1)⟩]

def exterior4Rows : List Pattern :=
  [⟨0, 12, 0, 0, -6⟩,
   ⟨0, 18, 0, 0, -4⟩,
   ⟨0, 24, 0, 0, -8⟩,
   ⟨0, 30, 0, 0, 218⟩,
   ⟨0, 42, 0, 0, 96⟩,
   ⟨0, 60, 0, 0, 260⟩,
   ⟨0, 84, 0, 0, 48⟩,
   ⟨0, 120, 0, 0, 48⟩,
   ⟨1, 6, -1260, -1050, 1⟩,
   ⟨1, 6, -840, -700, 2⟩,
   ⟨1, 6, -700, -560, 1⟩,
   ⟨1, 6, -630, -560, 1⟩,
   ⟨1, 6, -630, -525, 3⟩,
   ⟨1, 6, -420, -280, 1⟩,
   ⟨1, 6, -420, -210, 2⟩,
   ⟨1, 6, -420, 0, 1⟩,
   ⟨1, 6, -210, -140, 1⟩,
   ⟨1, 6, -210, -105, 2⟩,
   ⟨1, 6, -210, 0, 3⟩,
   ⟨1, 6, 0, 105, 4⟩,
   ⟨1, 6, 0, 140, 5⟩,
   ⟨1, 6, 0, 210, 10⟩,
   ⟨1, 6, 0, 420, 2⟩,
   ⟨1, 6, 105, 210, 1⟩,
   ⟨1, 6, 140, 210, 1⟩,
   ⟨1, 6, 140, 280, 2⟩,
   ⟨1, 6, 210, 315, 1⟩,
   ⟨1, 6, 210, 420, 4⟩,
   ⟨1, 6, 280, 420, 1⟩,
   ⟨1, 6, 420, 525, 3⟩,
   ⟨1, 6, 420, 560, 3⟩,
   ⟨1, 6, 420, 840, 1⟩,
   ⟨1, 6, 525, 630, 1⟩,
   ⟨1, 6, 560, 630, 1⟩,
   ⟨1, 6, 560, 700, 1⟩,
   ⟨1, 6, 630, 840, 3⟩,
   ⟨1, 6, 840, 945, 1⟩,
   ⟨1, 6, 840, 1050, 1⟩]

def exterior4Target : List Coefficient :=
  [⟨6, -624, 104, 0⟩,
   ⟨12, -576, 0, 0⟩,
   ⟨18, -384, 0, 0⟩,
   ⟨24, -384, 0, 0⟩,
   ⟨30, 5232, 0, 0⟩,
   ⟨42, 2304, 0, 0⟩,
   ⟨60, 6240, 0, 0⟩,
   ⟨84, 1152, 0, 0⟩,
   ⟨120, 1152, 0, 0⟩]

theorem exterior4_compression :
    exterior4Groups.map WeightGroup.compressed = exterior4Rows := by decide +kernel

private theorem exterior4_block0 :
    checkBlock 2520 60 true exterior4Rows exterior4Target 0 = true := by
  decide +kernel

private theorem exterior4_block1 :
    checkBlock 2520 60 true exterior4Rows exterior4Target 1 = true := by
  decide +kernel

private theorem exterior4_block2 :
    checkBlock 2520 60 true exterior4Rows exterior4Target 2 = true := by
  decide +kernel

private theorem exterior4_block3 :
    checkBlock 2520 60 true exterior4Rows exterior4Target 3 = true := by
  decide +kernel

private theorem exterior4_block4 :
    checkBlock 2520 60 true exterior4Rows exterior4Target 4 = true := by
  decide +kernel

private theorem exterior4_block5 :
    checkBlock 2520 60 true exterior4Rows exterior4Target 5 = true := by
  decide +kernel

private theorem exterior4_block6 :
    checkBlock 2520 60 true exterior4Rows exterior4Target 6 = true := by
  decide +kernel

private theorem exterior4_block7 :
    checkBlock 2520 60 true exterior4Rows exterior4Target 7 = true := by
  decide +kernel

private theorem exterior4_block8 :
    checkBlock 2520 60 true exterior4Rows exterior4Target 8 = true := by
  decide +kernel

private theorem exterior4_block9 :
    checkBlock 2520 60 true exterior4Rows exterior4Target 9 = true := by
  decide +kernel

private theorem exterior4_block10 :
    checkBlock 2520 60 true exterior4Rows exterior4Target 10 = true := by
  decide +kernel

private theorem exterior4_block11 :
    checkBlock 2520 60 true exterior4Rows exterior4Target 11 = true := by
  decide +kernel

private theorem exterior4_block12 :
    checkBlock 2520 60 true exterior4Rows exterior4Target 12 = true := by
  decide +kernel

private theorem exterior4_block13 :
    checkBlock 2520 60 true exterior4Rows exterior4Target 13 = true := by
  decide +kernel

private theorem exterior4_block14 :
    checkBlock 2520 60 true exterior4Rows exterior4Target 14 = true := by
  decide +kernel

private theorem exterior4_block15 :
    checkBlock 2520 60 true exterior4Rows exterior4Target 15 = true := by
  decide +kernel

private theorem exterior4_block16 :
    checkBlock 2520 60 true exterior4Rows exterior4Target 16 = true := by
  decide +kernel

private theorem exterior4_block17 :
    checkBlock 2520 60 true exterior4Rows exterior4Target 17 = true := by
  decide +kernel

private theorem exterior4_block18 :
    checkBlock 2520 60 true exterior4Rows exterior4Target 18 = true := by
  decide +kernel

private theorem exterior4_block19 :
    checkBlock 2520 60 true exterior4Rows exterior4Target 19 = true := by
  decide +kernel

private theorem exterior4_block20 :
    checkBlock 2520 60 true exterior4Rows exterior4Target 20 = true := by
  decide +kernel

private theorem exterior4_block21 :
    checkBlock 2520 60 true exterior4Rows exterior4Target 21 = true := by
  decide +kernel

private theorem exterior4_block22 :
    checkBlock 2520 60 true exterior4Rows exterior4Target 22 = true := by
  decide +kernel

private theorem exterior4_block23 :
    checkBlock 2520 60 true exterior4Rows exterior4Target 23 = true := by
  decide +kernel

private theorem exterior4_block24 :
    checkBlock 2520 60 true exterior4Rows exterior4Target 24 = true := by
  decide +kernel

private theorem exterior4_block25 :
    checkBlock 2520 60 true exterior4Rows exterior4Target 25 = true := by
  decide +kernel

private theorem exterior4_block26 :
    checkBlock 2520 60 true exterior4Rows exterior4Target 26 = true := by
  decide +kernel

private theorem exterior4_block27 :
    checkBlock 2520 60 true exterior4Rows exterior4Target 27 = true := by
  decide +kernel

private theorem exterior4_block28 :
    checkBlock 2520 60 true exterior4Rows exterior4Target 28 = true := by
  decide +kernel

private theorem exterior4_block29 :
    checkBlock 2520 60 true exterior4Rows exterior4Target 29 = true := by
  decide +kernel

private theorem exterior4_block30 :
    checkBlock 2520 60 true exterior4Rows exterior4Target 30 = true := by
  decide +kernel

private theorem exterior4_block31 :
    checkBlock 2520 60 true exterior4Rows exterior4Target 31 = true := by
  decide +kernel

private theorem exterior4_block32 :
    checkBlock 2520 60 true exterior4Rows exterior4Target 32 = true := by
  decide +kernel

private theorem exterior4_block33 :
    checkBlock 2520 60 true exterior4Rows exterior4Target 33 = true := by
  decide +kernel

private theorem exterior4_block34 :
    checkBlock 2520 60 true exterior4Rows exterior4Target 34 = true := by
  decide +kernel

private theorem exterior4_block35 :
    checkBlock 2520 60 true exterior4Rows exterior4Target 35 = true := by
  decide +kernel

private theorem exterior4_block36 :
    checkBlock 2520 60 true exterior4Rows exterior4Target 36 = true := by
  decide +kernel

private theorem exterior4_block37 :
    checkBlock 2520 60 true exterior4Rows exterior4Target 37 = true := by
  decide +kernel

private theorem exterior4_block38 :
    checkBlock 2520 60 true exterior4Rows exterior4Target 38 = true := by
  decide +kernel

private theorem exterior4_block39 :
    checkBlock 2520 60 true exterior4Rows exterior4Target 39 = true := by
  decide +kernel

private theorem exterior4_block40 :
    checkBlock 2520 60 true exterior4Rows exterior4Target 40 = true := by
  decide +kernel

private theorem exterior4_block41 :
    checkBlock 2520 60 true exterior4Rows exterior4Target 41 = true := by
  decide +kernel

theorem exterior4_checked :
    checkCertificate 2520 true exterior4Rows exterior4Target = true := by
  apply certificate_from_blocks (B := 60) (by decide) (by decide) _ _ _
  · decide +kernel
  · decide +kernel
  · intro k hk
    change k < 42 at hk
    interval_cases k
    · exact exterior4_block0
    · exact exterior4_block1
    · exact exterior4_block2
    · exact exterior4_block3
    · exact exterior4_block4
    · exact exterior4_block5
    · exact exterior4_block6
    · exact exterior4_block7
    · exact exterior4_block8
    · exact exterior4_block9
    · exact exterior4_block10
    · exact exterior4_block11
    · exact exterior4_block12
    · exact exterior4_block13
    · exact exterior4_block14
    · exact exterior4_block15
    · exact exterior4_block16
    · exact exterior4_block17
    · exact exterior4_block18
    · exact exterior4_block19
    · exact exterior4_block20
    · exact exterior4_block21
    · exact exterior4_block22
    · exact exterior4_block23
    · exact exterior4_block24
    · exact exterior4_block25
    · exact exterior4_block26
    · exact exterior4_block27
    · exact exterior4_block28
    · exact exterior4_block29
    · exact exterior4_block30
    · exact exterior4_block31
    · exact exterior4_block32
    · exact exterior4_block33
    · exact exterior4_block34
    · exact exterior4_block35
    · exact exterior4_block36
    · exact exterior4_block37
    · exact exterior4_block38
    · exact exterior4_block39
    · exact exterior4_block40
    · exact exterior4_block41

theorem exterior4_count (n : ℤ) (heven : n%2=0) :
    patternSum 2520 (exterior4Groups.flatMap WeightGroup.expanded) n =
      targetSum exterior4Target n := by
  rw [compression_sound,exterior4_compression]
  exact certificate_sound (by decide : 0 < 2520) (by decide) _ _ _ exterior4_checked n (fun _ => heven)

def exterior5Groups : List WeightGroup :=
  [⟨⟨0, 24, 0, 0, 0⟩, List.replicate 2 (-1)⟩,
   ⟨⟨0, 30, 0, 0, 0⟩, List.replicate 94 (1)⟩,
   ⟨⟨0, 42, 0, 0, 0⟩, List.replicate 16 (1)⟩,
   ⟨⟨0, 60, 0, 0, 0⟩, List.replicate 120 (1)⟩,
   ⟨⟨0, 84, 0, 0, 0⟩, List.replicate 12 (1)⟩,
   ⟨⟨0, 120, 0, 0, 0⟩, List.replicate 12 (1)⟩,
   ⟨⟨1, 6, -210, -175, 0⟩, List.replicate 1 (1)⟩,
   ⟨⟨1, 6, -70, -35, 0⟩, List.replicate 1 (1)⟩,
   ⟨⟨1, 6, -70, 0, 0⟩, List.replicate 2 (1)⟩,
   ⟨⟨1, 6, 0, 35, 0⟩, List.replicate 1 (1)⟩,
   ⟨⟨1, 6, 0, 70, 0⟩, List.replicate 1 (1)⟩,
   ⟨⟨1, 6, 70, 140, 0⟩, List.replicate 1 (1)⟩,
   ⟨⟨1, 6, 140, 175, 0⟩, List.replicate 1 (1)⟩]

def exterior5Rows : List Pattern :=
  [⟨0, 24, 0, 0, -2⟩,
   ⟨0, 30, 0, 0, 94⟩,
   ⟨0, 42, 0, 0, 16⟩,
   ⟨0, 60, 0, 0, 120⟩,
   ⟨0, 84, 0, 0, 12⟩,
   ⟨0, 120, 0, 0, 12⟩,
   ⟨1, 6, -210, -175, 1⟩,
   ⟨1, 6, -70, -35, 1⟩,
   ⟨1, 6, -70, 0, 2⟩,
   ⟨1, 6, 0, 35, 1⟩,
   ⟨1, 6, 0, 70, 1⟩,
   ⟨1, 6, 70, 140, 1⟩,
   ⟨1, 6, 140, 175, 1⟩]

def exterior5Target : List Coefficient :=
  [⟨6, -72, 12, 0⟩,
   ⟨12, -72, 0, 0⟩,
   ⟨24, -96, 0, 0⟩,
   ⟨30, 2256, 0, 0⟩,
   ⟨42, 384, 0, 0⟩,
   ⟨60, 2880, 0, 0⟩,
   ⟨84, 288, 0, 0⟩,
   ⟨120, 288, 0, 0⟩]

theorem exterior5_compression :
    exterior5Groups.map WeightGroup.compressed = exterior5Rows := by decide +kernel

private theorem exterior5_block0 :
    checkBlock 840 60 true exterior5Rows exterior5Target 0 = true := by
  decide +kernel

private theorem exterior5_block1 :
    checkBlock 840 60 true exterior5Rows exterior5Target 1 = true := by
  decide +kernel

private theorem exterior5_block2 :
    checkBlock 840 60 true exterior5Rows exterior5Target 2 = true := by
  decide +kernel

private theorem exterior5_block3 :
    checkBlock 840 60 true exterior5Rows exterior5Target 3 = true := by
  decide +kernel

private theorem exterior5_block4 :
    checkBlock 840 60 true exterior5Rows exterior5Target 4 = true := by
  decide +kernel

private theorem exterior5_block5 :
    checkBlock 840 60 true exterior5Rows exterior5Target 5 = true := by
  decide +kernel

private theorem exterior5_block6 :
    checkBlock 840 60 true exterior5Rows exterior5Target 6 = true := by
  decide +kernel

private theorem exterior5_block7 :
    checkBlock 840 60 true exterior5Rows exterior5Target 7 = true := by
  decide +kernel

private theorem exterior5_block8 :
    checkBlock 840 60 true exterior5Rows exterior5Target 8 = true := by
  decide +kernel

private theorem exterior5_block9 :
    checkBlock 840 60 true exterior5Rows exterior5Target 9 = true := by
  decide +kernel

private theorem exterior5_block10 :
    checkBlock 840 60 true exterior5Rows exterior5Target 10 = true := by
  decide +kernel

private theorem exterior5_block11 :
    checkBlock 840 60 true exterior5Rows exterior5Target 11 = true := by
  decide +kernel

private theorem exterior5_block12 :
    checkBlock 840 60 true exterior5Rows exterior5Target 12 = true := by
  decide +kernel

private theorem exterior5_block13 :
    checkBlock 840 60 true exterior5Rows exterior5Target 13 = true := by
  decide +kernel

theorem exterior5_checked :
    checkCertificate 840 true exterior5Rows exterior5Target = true := by
  apply certificate_from_blocks (B := 60) (by decide) (by decide) _ _ _
  · decide +kernel
  · decide +kernel
  · intro k hk
    change k < 14 at hk
    interval_cases k
    · exact exterior5_block0
    · exact exterior5_block1
    · exact exterior5_block2
    · exact exterior5_block3
    · exact exterior5_block4
    · exact exterior5_block5
    · exact exterior5_block6
    · exact exterior5_block7
    · exact exterior5_block8
    · exact exterior5_block9
    · exact exterior5_block10
    · exact exterior5_block11
    · exact exterior5_block12
    · exact exterior5_block13

theorem exterior5_count (n : ℤ) (heven : n%2=0) :
    patternSum 840 (exterior5Groups.flatMap WeightGroup.expanded) n =
      targetSum exterior5Target n := by
  rw [compression_sound,exterior5_compression]
  exact certificate_sound (by decide : 0 < 840) (by decide) _ _ _ exterior5_checked n (fun _ => heven)

def exterior6Groups : List WeightGroup :=
  [⟨⟨0, 30, 0, 0, 0⟩, List.replicate 22 (1)⟩,
   ⟨⟨0, 60, 0, 0, 0⟩, List.replicate 48 (1)⟩]

def exterior6Rows : List Pattern :=
  [⟨0, 30, 0, 0, 22⟩,
   ⟨0, 60, 0, 0, 48⟩]

def exterior6Target : List Coefficient :=
  [⟨30, 528, 0, 0⟩,
   ⟨60, 1152, 0, 0⟩]

theorem exterior6_compression :
    exterior6Groups.map WeightGroup.compressed = exterior6Rows := by decide +kernel

private theorem exterior6_block0 :
    checkBlock 60 60 true exterior6Rows exterior6Target 0 = true := by
  decide +kernel

theorem exterior6_checked :
    checkCertificate 60 true exterior6Rows exterior6Target = true := by
  apply certificate_from_blocks (B := 60) (by decide) (by decide) _ _ _
  · decide +kernel
  · decide +kernel
  · intro k hk
    change k < 1 at hk
    interval_cases k
    · exact exterior6_block0

theorem exterior6_count (n : ℤ) (heven : n%2=0) :
    patternSum 60 (exterior6Groups.flatMap WeightGroup.expanded) n =
      targetSum exterior6Target n := by
  rw [compression_sound,exterior6_compression]
  exact certificate_sound (by decide : 0 < 60) (by decide) _ _ _ exterior6_checked n (fun _ => heven)

def exterior7Groups : List WeightGroup :=
  [⟨⟨0, 30, 0, 0, 0⟩, List.replicate 2 (1)⟩,
   ⟨⟨0, 60, 0, 0, 0⟩, List.replicate 8 (1)⟩]

def exterior7Rows : List Pattern :=
  [⟨0, 30, 0, 0, 2⟩,
   ⟨0, 60, 0, 0, 8⟩]

def exterior7Target : List Coefficient :=
  [⟨30, 48, 0, 0⟩,
   ⟨60, 192, 0, 0⟩]

theorem exterior7_compression :
    exterior7Groups.map WeightGroup.compressed = exterior7Rows := by decide +kernel

private theorem exterior7_block0 :
    checkBlock 60 60 true exterior7Rows exterior7Target 0 = true := by
  decide +kernel

theorem exterior7_checked :
    checkCertificate 60 true exterior7Rows exterior7Target = true := by
  apply certificate_from_blocks (B := 60) (by decide) (by decide) _ _ _
  · decide +kernel
  · decide +kernel
  · intro k hk
    change k < 1 at hk
    interval_cases k
    · exact exterior7_block0

theorem exterior7_count (n : ℤ) (heven : n%2=0) :
    patternSum 60 (exterior7Groups.flatMap WeightGroup.expanded) n =
      targetSum exterior7Target n := by
  rw [compression_sound,exterior7_compression]
  exact certificate_sound (by decide : 0 < 60) (by decide) _ _ _ exterior7_checked n (fun _ => heven)

#print axioms interior3_count
#print axioms interior4_count
#print axioms interior5_count
#print axioms interior6_count
#print axioms interior7_count
#print axioms exterior3_count
#print axioms exterior4_count
#print axioms exterior5_count
#print axioms exterior6_count
#print axioms exterior7_count

end ElementaryCountCore
