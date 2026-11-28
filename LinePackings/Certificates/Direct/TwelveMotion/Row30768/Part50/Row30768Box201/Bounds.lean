module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.TwelveMotion.Row30768.Data

public import LinePackings.Certificates.Direct.TwelveMotion.Row30768.Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Motion replay on coherence interval 201
-/

@[expose] public section
namespace LinePackings.Certificates.Direct.TwelveMotion.Row30768
open Census Census.PackedDisk RankThreeGram

set_option maxHeartbeats 2000000
set_option maxRecDepth 32000


def box201Bounds : ScaledIntervals.Bounds := (208323026082449, 208345588982668)

def box201StartRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart (PackedGram.pattern code.edges) cuts box201Bounds))).map Grid.toRows)
def box201Start : Option (Grid 12) := box201StartRows.map Grid.ofRows
theorem box201Start_eq : (some (angleStart (PackedGram.pattern code.edges) cuts box201Bounds)) = box201Start := by decide +kernel

def box201_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box201Start.bind (run (encodedSigns sides) 8 0x65a84097a18673943281759031909170))).map Grid.toRows)
def box201_gram0_run0 : Option (Grid 12) := box201_gram0_run0Rows.map Grid.ofRows
theorem box201_gram0_run0_eq : (box201Start.bind (run (encodedSigns sides) 8 0x65a84097a18673943281759031909170)) = box201_gram0_run0 := by decide +kernel

theorem box201_gram0_run : box201Start.bind (run (encodedSigns sides) 8 0x65a84097a18673943281759031909170) = box201_gram0_run0 :=
  box201_gram0_run0_eq

def box201_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box201_gram0_run0 0 0 3 5 (-114400927583632) false).map Grid.toRows)
def box201_gram0_left : Option (Grid 12) := box201_gram0_leftRows.map Grid.ofRows
theorem box201_gram0_left_eq : splitChild? (encodedSigns sides) box201_gram0_run0 0 0 3 5 (-114400927583632) false = box201_gram0_left := by decide +kernel

def box201_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box201_gram0_run0 0 0 3 5 (-114400927583632) true).map Grid.toRows)
def box201_gram0_right : Option (Grid 12) := box201_gram0_rightRows.map Grid.ofRows
theorem box201_gram0_right_eq : splitChild? (encodedSigns sides) box201_gram0_run0 0 0 3 5 (-114400927583632) true = box201_gram0_right := by decide +kernel

def box201_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box201_gram0_left.bind (run (encodedSigns sides) 6 0xb3a563a5a053534132503150))).map Grid.toRows)
def box201_gram1_run0 : Option (Grid 12) := box201_gram1_run0Rows.map Grid.ofRows
theorem box201_gram1_run0_eq : (box201_gram0_left.bind (run (encodedSigns sides) 6 0xb3a563a5a053534132503150)) = box201_gram1_run0 := by decide +kernel

theorem box201_gram1_run : box201_gram0_left.bind (run (encodedSigns sides) 6 0xb3a563a5a053534132503150) = box201_gram1_run0 :=
  box201_gram1_run0_eq

def box201_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box201_gram1_run0 0 0 1 3 (79031567354966) false).map Grid.toRows)
def box201_gram1_left : Option (Grid 12) := box201_gram1_leftRows.map Grid.ofRows
theorem box201_gram1_left_eq : splitChild? (encodedSigns sides) box201_gram1_run0 0 0 1 3 (79031567354966) false = box201_gram1_left := by decide +kernel

def box201_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box201_gram1_run0 0 0 1 3 (79031567354966) true).map Grid.toRows)
def box201_gram1_right : Option (Grid 12) := box201_gram1_rightRows.map Grid.ofRows
theorem box201_gram1_right_eq : splitChild? (encodedSigns sides) box201_gram1_run0 0 0 1 3 (79031567354966) true = box201_gram1_right := by decide +kernel

theorem box201_gram2_run : box201_gram1_left.bind (run (encodedSigns sides) 0 0x0) = box201_gram1_left :=
  run_from_zero (encodedSigns sides) 0 box201_gram1_left

def box201_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box201_gram1_left 0 0 1 3 (52960680212306) false).map Grid.toRows)
def box201_gram2_left : Option (Grid 12) := box201_gram2_leftRows.map Grid.ofRows
theorem box201_gram2_left_eq : splitChild? (encodedSigns sides) box201_gram1_left 0 0 1 3 (52960680212306) false = box201_gram2_left := by decide +kernel

def box201_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box201_gram1_left 0 0 1 3 (52960680212306) true).map Grid.toRows)
def box201_gram2_right : Option (Grid 12) := box201_gram2_rightRows.map Grid.ofRows
theorem box201_gram2_right_eq : splitChild? (encodedSigns sides) box201_gram1_left 0 0 1 3 (52960680212306) true = box201_gram2_right := by decide +kernel

theorem box201_gram3_run : box201_gram2_left.bind (run (encodedSigns sides) 0 0x0) = box201_gram2_left :=
  run_from_zero (encodedSigns sides) 0 box201_gram2_left

def box201_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box201_gram2_left 0 0 3 5 (-135168271705108) false).map Grid.toRows)
def box201_gram3_left : Option (Grid 12) := box201_gram3_leftRows.map Grid.ofRows
theorem box201_gram3_left_eq : splitChild? (encodedSigns sides) box201_gram2_left 0 0 3 5 (-135168271705108) false = box201_gram3_left := by decide +kernel

def box201_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box201_gram2_left 0 0 3 5 (-135168271705108) true).map Grid.toRows)
def box201_gram3_right : Option (Grid 12) := box201_gram3_rightRows.map Grid.ofRows
theorem box201_gram3_right_eq : splitChild? (encodedSigns sides) box201_gram2_left 0 0 3 5 (-135168271705108) true = box201_gram3_right := by decide +kernel

def box201_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box201_gram3_left.bind (run (encodedSigns sides) 4 0xb3a5a153a0534053))).map Grid.toRows)
def box201_gram4_run0 : Option (Grid 12) := box201_gram4_run0Rows.map Grid.ofRows
theorem box201_gram4_run0_eq : (box201_gram3_left.bind (run (encodedSigns sides) 4 0xb3a5a153a0534053)) = box201_gram4_run0 := by decide +kernel

theorem box201_gram4_run : box201_gram3_left.bind (run (encodedSigns sides) 4 0xb3a5a153a0534053) = box201_gram4_run0 :=
  box201_gram4_run0_eq

def box201_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box201_gram4_run0 0 0 1 3 (39925236640976) false).map Grid.toRows)
def box201_gram4_left : Option (Grid 12) := box201_gram4_leftRows.map Grid.ofRows
theorem box201_gram4_left_eq : splitChild? (encodedSigns sides) box201_gram4_run0 0 0 1 3 (39925236640976) false = box201_gram4_left := by decide +kernel

def box201_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box201_gram4_run0 0 0 1 3 (39925236640976) true).map Grid.toRows)
def box201_gram4_right : Option (Grid 12) := box201_gram4_rightRows.map Grid.ofRows
theorem box201_gram4_right_eq : splitChild? (encodedSigns sides) box201_gram4_run0 0 0 1 3 (39925236640976) true = box201_gram4_right := by decide +kernel

def box201_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box201_gram4_left.bind (run (encodedSigns sides) 5 0x43515341504140317310))).map Grid.toRows)
def box201_gram5_run0 : Option (Grid 12) := box201_gram5_run0Rows.map Grid.ofRows
theorem box201_gram5_run0_eq : (box201_gram4_left.bind (run (encodedSigns sides) 5 0x43515341504140317310)) = box201_gram5_run0 := by decide +kernel

theorem box201_gram5_run : box201_gram4_left.bind (run (encodedSigns sides) 5 0x43515341504140317310) = box201_gram5_run0 :=
  box201_gram5_run0_eq

def box201_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box201_gram5_run0 0 0 3 5 (-143498629033074) false).map Grid.toRows)
def box201_gram5_left : Option (Grid 12) := box201_gram5_leftRows.map Grid.ofRows
theorem box201_gram5_left_eq : splitChild? (encodedSigns sides) box201_gram5_run0 0 0 3 5 (-143498629033074) false = box201_gram5_left := by decide +kernel

def box201_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box201_gram5_run0 0 0 3 5 (-143498629033074) true).map Grid.toRows)
def box201_gram5_right : Option (Grid 12) := box201_gram5_rightRows.map Grid.ofRows
theorem box201_gram5_right_eq : splitChild? (encodedSigns sides) box201_gram5_run0 0 0 3 5 (-143498629033074) true = box201_gram5_right := by decide +kernel

def box201_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box201_gram5_right.bind (run (encodedSigns sides) 8 0x4097b18681958095948591839083805371438672b891738176318431b18681958095a893849391839083714373816381873181958095a985b893985391539143))).map Grid.toRows)
def box201_gram7_run0 : Option (Grid 12) := box201_gram7_run0Rows.map Grid.ofRows
theorem box201_gram7_run0_eq : (box201_gram5_right.bind (run (encodedSigns sides) 8 0x4097b18681958095948591839083805371438672b891738176318431b18681958095a893849391839083714373816381873181958095a985b893985391539143)) = box201_gram7_run0 := by decide +kernel

def box201_gram7_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box201_gram7_run0.bind (run (encodedSigns sides) 8 0x4097b18681958095948591839083805371438672b891738176318431b18681958095a893849391839083714373816381))).map Grid.toRows)
def box201_gram7_run8 : Option (Grid 12) := box201_gram7_run8Rows.map Grid.ofRows
theorem box201_gram7_run8_eq : (box201_gram7_run0.bind (run (encodedSigns sides) 8 0x4097b18681958095948591839083805371438672b891738176318431b18681958095a893849391839083714373816381)) = box201_gram7_run8 := by decide +kernel

def box201_gram7_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box201_gram7_run8.bind (run (encodedSigns sides) 8 0x4097b18681958095948591839083805371438672b891738176318431b1868195))).map Grid.toRows)
def box201_gram7_run16 : Option (Grid 12) := box201_gram7_run16Rows.map Grid.ofRows
theorem box201_gram7_run16_eq : (box201_gram7_run8.bind (run (encodedSigns sides) 8 0x4097b18681958095948591839083805371438672b891738176318431b1868195)) = box201_gram7_run16 := by decide +kernel

def box201_gram7_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box201_gram7_run16.bind (run (encodedSigns sides) 8 0x4097b186819580959485918390838053))).map Grid.toRows)
def box201_gram7_run24 : Option (Grid 12) := box201_gram7_run24Rows.map Grid.ofRows
theorem box201_gram7_run24_eq : (box201_gram7_run16.bind (run (encodedSigns sides) 8 0x4097b186819580959485918390838053)) = box201_gram7_run24 := by decide +kernel

theorem box201_gram7_run : box201_gram5_right.bind (run (encodedSigns sides) 32 0x4097b18681958095948591839083805371438672b891738176318431b18681958095a893849391839083714373816381873181958095a985b893985391539143) = box201_gram7_run24 :=
  run_from_eq (encodedSigns sides) 8 24 0x4097b18681958095948591839083805371438672b891738176318431b18681958095a893849391839083714373816381873181958095a985b893985391539143 box201_gram7_run0_eq (run_from_eq (encodedSigns sides) 8 16 0x4097b18681958095948591839083805371438672b891738176318431b18681958095a893849391839083714373816381 box201_gram7_run8_eq (run_from_eq (encodedSigns sides) 8 8 0x4097b18681958095948591839083805371438672b891738176318431b1868195 box201_gram7_run16_eq (box201_gram7_run24_eq)))

def box201_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box201_gram7_run24 0 0 1 3 (33407514855311) false).map Grid.toRows)
def box201_gram7_left : Option (Grid 12) := box201_gram7_leftRows.map Grid.ofRows
theorem box201_gram7_left_eq : splitChild? (encodedSigns sides) box201_gram7_run24 0 0 1 3 (33407514855311) false = box201_gram7_left := by decide +kernel

def box201_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box201_gram7_run24 0 0 1 3 (33407514855311) true).map Grid.toRows)
def box201_gram7_right : Option (Grid 12) := box201_gram7_rightRows.map Grid.ofRows
theorem box201_gram7_right_eq : splitChild? (encodedSigns sides) box201_gram7_run24 0 0 1 3 (33407514855311) true = box201_gram7_right := by decide +kernel

def box201_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box201_gram3_right.bind (run (encodedSigns sides) 1 0x9853))).map Grid.toRows)
def box201_gram15_run0 : Option (Grid 12) := box201_gram15_run0Rows.map Grid.ofRows
theorem box201_gram15_run0_eq : (box201_gram3_right.bind (run (encodedSigns sides) 1 0x9853)) = box201_gram15_run0 := by decide +kernel

theorem box201_gram15_run : box201_gram3_right.bind (run (encodedSigns sides) 1 0x9853) = box201_gram15_run0 :=
  box201_gram15_run0_eq

def box201_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box201_gram15_run0 0 0 1 3 (39925236640976) false).map Grid.toRows)
def box201_gram15_left : Option (Grid 12) := box201_gram15_leftRows.map Grid.ofRows
theorem box201_gram15_left_eq : splitChild? (encodedSigns sides) box201_gram15_run0 0 0 1 3 (39925236640976) false = box201_gram15_left := by decide +kernel

def box201_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box201_gram15_run0 0 0 1 3 (39925236640976) true).map Grid.toRows)
def box201_gram15_right : Option (Grid 12) := box201_gram15_rightRows.map Grid.ofRows
theorem box201_gram15_right_eq : splitChild? (encodedSigns sides) box201_gram15_run0 0 0 1 3 (39925236640976) true = box201_gram15_right := by decide +kernel

theorem box201_gram38_run : box201_gram0_right.bind (run (encodedSigns sides) 0 0x0) = box201_gram0_right :=
  run_from_zero (encodedSigns sides) 0 box201_gram0_right

def box201_gram38_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box201_gram0_right 0 0 1 3 (112988163360937) false).map Grid.toRows)
def box201_gram38_left : Option (Grid 12) := box201_gram38_leftRows.map Grid.ofRows
theorem box201_gram38_left_eq : splitChild? (encodedSigns sides) box201_gram0_right 0 0 1 3 (112988163360937) false = box201_gram38_left := by decide +kernel

def box201_gram38_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box201_gram0_right 0 0 1 3 (112988163360937) true).map Grid.toRows)
def box201_gram38_right : Option (Grid 12) := box201_gram38_rightRows.map Grid.ofRows
theorem box201_gram38_right_eq : splitChild? (encodedSigns sides) box201_gram0_right 0 0 1 3 (112988163360937) true = box201_gram38_right := by decide +kernel

theorem box201_gram39_run : box201_gram38_left.bind (run (encodedSigns sides) 0 0x0) = box201_gram38_left :=
  run_from_zero (encodedSigns sides) 0 box201_gram38_left

def box201_gram39_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box201_gram38_left 0 0 3 5 (-70645360326639) false).map Grid.toRows)
def box201_gram39_left : Option (Grid 12) := box201_gram39_leftRows.map Grid.ofRows
theorem box201_gram39_left_eq : splitChild? (encodedSigns sides) box201_gram38_left 0 0 3 5 (-70645360326639) false = box201_gram39_left := by decide +kernel

def box201_gram39_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box201_gram38_left 0 0 3 5 (-70645360326639) true).map Grid.toRows)
def box201_gram39_right : Option (Grid 12) := box201_gram39_rightRows.map Grid.ofRows
theorem box201_gram39_right_eq : splitChild? (encodedSigns sides) box201_gram38_left 0 0 3 5 (-70645360326639) true = box201_gram39_right := by decide +kernel

theorem box201_gram40_run : box201_gram39_left.bind (run (encodedSigns sides) 0 0x0) = box201_gram39_left :=
  run_from_zero (encodedSigns sides) 0 box201_gram39_left

def box201_gram40_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box201_gram39_left 0 0 1 3 (69938978215291) false).map Grid.toRows)
def box201_gram40_left : Option (Grid 12) := box201_gram40_leftRows.map Grid.ofRows
theorem box201_gram40_left_eq : splitChild? (encodedSigns sides) box201_gram39_left 0 0 1 3 (69938978215291) false = box201_gram40_left := by decide +kernel

def box201_gram40_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box201_gram39_left 0 0 1 3 (69938978215291) true).map Grid.toRows)
def box201_gram40_right : Option (Grid 12) := box201_gram40_rightRows.map Grid.ofRows
theorem box201_gram40_right_eq : splitChild? (encodedSigns sides) box201_gram39_left 0 0 1 3 (69938978215291) true = box201_gram40_right := by decide +kernel

def box201_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box201_gram40_left.bind (run (encodedSigns sides) 1 0x6310))).map Grid.toRows)
def box201_gram41_run0 : Option (Grid 12) := box201_gram41_run0Rows.map Grid.ofRows
theorem box201_gram41_run0_eq : (box201_gram40_left.bind (run (encodedSigns sides) 1 0x6310)) = box201_gram41_run0 := by decide +kernel

theorem box201_gram41_run : box201_gram40_left.bind (run (encodedSigns sides) 1 0x6310) = box201_gram41_run0 :=
  box201_gram41_run0_eq

def box201_gram41_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box201_gram41_run0 0 0 3 5 (-92523143955136) false).map Grid.toRows)
def box201_gram41_left : Option (Grid 12) := box201_gram41_leftRows.map Grid.ofRows
theorem box201_gram41_left_eq : splitChild? (encodedSigns sides) box201_gram41_run0 0 0 3 5 (-92523143955136) false = box201_gram41_left := by decide +kernel

def box201_gram41_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box201_gram41_run0 0 0 3 5 (-92523143955136) true).map Grid.toRows)
def box201_gram41_right : Option (Grid 12) := box201_gram41_rightRows.map Grid.ofRows
theorem box201_gram41_right_eq : splitChild? (encodedSigns sides) box201_gram41_run0 0 0 3 5 (-92523143955136) true = box201_gram41_right := by decide +kernel

def box201_gram56_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box201_gram40_right.bind (run (encodedSigns sides) 2 0x63813281))).map Grid.toRows)
def box201_gram56_run0 : Option (Grid 12) := box201_gram56_run0Rows.map Grid.ofRows
theorem box201_gram56_run0_eq : (box201_gram40_right.bind (run (encodedSigns sides) 2 0x63813281)) = box201_gram56_run0 := by decide +kernel

theorem box201_gram56_run : box201_gram40_right.bind (run (encodedSigns sides) 2 0x63813281) = box201_gram56_run0 :=
  box201_gram56_run0_eq

def box201_gram56_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box201_gram56_run0 0 0 3 5 (-92523143955136) false).map Grid.toRows)
def box201_gram56_left : Option (Grid 12) := box201_gram56_leftRows.map Grid.ofRows
theorem box201_gram56_left_eq : splitChild? (encodedSigns sides) box201_gram56_run0 0 0 3 5 (-92523143955136) false = box201_gram56_left := by decide +kernel

def box201_gram56_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box201_gram56_run0 0 0 3 5 (-92523143955136) true).map Grid.toRows)
def box201_gram56_right : Option (Grid 12) := box201_gram56_rightRows.map Grid.ofRows
theorem box201_gram56_right_eq : splitChild? (encodedSigns sides) box201_gram56_run0 0 0 3 5 (-92523143955136) true = box201_gram56_right := by decide +kernel

end LinePackings.Certificates.Direct.TwelveMotion.Row30768
