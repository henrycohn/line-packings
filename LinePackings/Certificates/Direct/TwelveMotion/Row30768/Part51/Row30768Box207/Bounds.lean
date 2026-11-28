module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.TwelveMotion.Row30768.Data

public import LinePackings.Certificates.Direct.TwelveMotion.Row30768.Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Motion replay on coherence interval 207
-/

@[expose] public section
namespace LinePackings.Certificates.Direct.TwelveMotion.Row30768
open Census Census.PackedDisk RankThreeGram

set_option maxHeartbeats 2000000
set_option maxRecDepth 32000


def box207Bounds : ScaledIntervals.Bounds := (208458403483761, 208480966383980)

def box207StartRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart (PackedGram.pattern code.edges) cuts box207Bounds))).map Grid.toRows)
def box207Start : Option (Grid 12) := box207StartRows.map Grid.ofRows
theorem box207Start_eq : (some (angleStart (PackedGram.pattern code.edges) cuts box207Bounds)) = box207Start := by decide +kernel

def box207_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box207Start.bind (run (encodedSigns sides) 8 0x65a8409784a6a18673943281759031909170))).map Grid.toRows)
def box207_gram0_run0 : Option (Grid 12) := box207_gram0_run0Rows.map Grid.ofRows
theorem box207_gram0_run0_eq : (box207Start.bind (run (encodedSigns sides) 8 0x65a8409784a6a18673943281759031909170)) = box207_gram0_run0 := by decide +kernel

def box207_gram0_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box207_gram0_run0.bind (run (encodedSigns sides) 1 0x65a8))).map Grid.toRows)
def box207_gram0_run8 : Option (Grid 12) := box207_gram0_run8Rows.map Grid.ofRows
theorem box207_gram0_run8_eq : (box207_gram0_run0.bind (run (encodedSigns sides) 1 0x65a8)) = box207_gram0_run8 := by decide +kernel

theorem box207_gram0_run : box207Start.bind (run (encodedSigns sides) 9 0x65a8409784a6a18673943281759031909170) = box207_gram0_run8 :=
  run_from_eq (encodedSigns sides) 8 1 0x65a8409784a6a18673943281759031909170 box207_gram0_run0_eq (box207_gram0_run8_eq)

def box207_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box207_gram0_run8 0 0 3 5 (-114281178312735) false).map Grid.toRows)
def box207_gram0_left : Option (Grid 12) := box207_gram0_leftRows.map Grid.ofRows
theorem box207_gram0_left_eq : splitChild? (encodedSigns sides) box207_gram0_run8 0 0 3 5 (-114281178312735) false = box207_gram0_left := by decide +kernel

def box207_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box207_gram0_run8 0 0 3 5 (-114281178312735) true).map Grid.toRows)
def box207_gram0_right : Option (Grid 12) := box207_gram0_rightRows.map Grid.ofRows
theorem box207_gram0_right_eq : splitChild? (encodedSigns sides) box207_gram0_run8 0 0 3 5 (-114281178312735) true = box207_gram0_right := by decide +kernel

def box207_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box207_gram0_left.bind (run (encodedSigns sides) 6 0xb3a563a5a053534132503150))).map Grid.toRows)
def box207_gram1_run0 : Option (Grid 12) := box207_gram1_run0Rows.map Grid.ofRows
theorem box207_gram1_run0_eq : (box207_gram0_left.bind (run (encodedSigns sides) 6 0xb3a563a5a053534132503150)) = box207_gram1_run0 := by decide +kernel

theorem box207_gram1_run : box207_gram0_left.bind (run (encodedSigns sides) 6 0xb3a563a5a053534132503150) = box207_gram1_run0 :=
  box207_gram1_run0_eq

def box207_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box207_gram1_run0 0 0 1 3 (79216184397873) false).map Grid.toRows)
def box207_gram1_left : Option (Grid 12) := box207_gram1_leftRows.map Grid.ofRows
theorem box207_gram1_left_eq : splitChild? (encodedSigns sides) box207_gram1_run0 0 0 1 3 (79216184397873) false = box207_gram1_left := by decide +kernel

def box207_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box207_gram1_run0 0 0 1 3 (79216184397873) true).map Grid.toRows)
def box207_gram1_right : Option (Grid 12) := box207_gram1_rightRows.map Grid.ofRows
theorem box207_gram1_right_eq : splitChild? (encodedSigns sides) box207_gram1_run0 0 0 1 3 (79216184397873) true = box207_gram1_right := by decide +kernel

theorem box207_gram2_run : box207_gram1_left.bind (run (encodedSigns sides) 0 0x0) = box207_gram1_left :=
  run_from_zero (encodedSigns sides) 0 box207_gram1_left

def box207_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box207_gram1_left 0 0 1 3 (53253442740396) false).map Grid.toRows)
def box207_gram2_left : Option (Grid 12) := box207_gram2_leftRows.map Grid.ofRows
theorem box207_gram2_left_eq : splitChild? (encodedSigns sides) box207_gram1_left 0 0 1 3 (53253442740396) false = box207_gram2_left := by decide +kernel

def box207_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box207_gram1_left 0 0 1 3 (53253442740396) true).map Grid.toRows)
def box207_gram2_right : Option (Grid 12) := box207_gram2_rightRows.map Grid.ofRows
theorem box207_gram2_right_eq : splitChild? (encodedSigns sides) box207_gram1_left 0 0 1 3 (53253442740396) true = box207_gram2_right := by decide +kernel

theorem box207_gram3_run : box207_gram2_left.bind (run (encodedSigns sides) 0 0x0) = box207_gram2_left :=
  run_from_zero (encodedSigns sides) 0 box207_gram2_left

def box207_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box207_gram2_left 0 0 3 5 (-134834767179637) false).map Grid.toRows)
def box207_gram3_left : Option (Grid 12) := box207_gram3_leftRows.map Grid.ofRows
theorem box207_gram3_left_eq : splitChild? (encodedSigns sides) box207_gram2_left 0 0 3 5 (-134834767179637) false = box207_gram3_left := by decide +kernel

def box207_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box207_gram2_left 0 0 3 5 (-134834767179637) true).map Grid.toRows)
def box207_gram3_right : Option (Grid 12) := box207_gram3_rightRows.map Grid.ofRows
theorem box207_gram3_right_eq : splitChild? (encodedSigns sides) box207_gram2_left 0 0 3 5 (-134834767179637) true = box207_gram3_right := by decide +kernel

def box207_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box207_gram3_left.bind (run (encodedSigns sides) 4 0xb3a5a153a0534053))).map Grid.toRows)
def box207_gram4_run0 : Option (Grid 12) := box207_gram4_run0Rows.map Grid.ofRows
theorem box207_gram4_run0_eq : (box207_gram3_left.bind (run (encodedSigns sides) 4 0xb3a5a153a0534053)) = box207_gram4_run0 := by decide +kernel

theorem box207_gram4_run : box207_gram3_left.bind (run (encodedSigns sides) 4 0xb3a5a153a0534053) = box207_gram4_run0 :=
  box207_gram4_run0_eq

def box207_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box207_gram4_run0 0 0 1 3 (40272071911658) false).map Grid.toRows)
def box207_gram4_left : Option (Grid 12) := box207_gram4_leftRows.map Grid.ofRows
theorem box207_gram4_left_eq : splitChild? (encodedSigns sides) box207_gram4_run0 0 0 1 3 (40272071911658) false = box207_gram4_left := by decide +kernel

def box207_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box207_gram4_run0 0 0 1 3 (40272071911658) true).map Grid.toRows)
def box207_gram4_right : Option (Grid 12) := box207_gram4_rightRows.map Grid.ofRows
theorem box207_gram4_right_eq : splitChild? (encodedSigns sides) box207_gram4_run0 0 0 1 3 (40272071911658) true = box207_gram4_right := by decide +kernel

def box207_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box207_gram4_left.bind (run (encodedSigns sides) 5 0x43515341504140317310))).map Grid.toRows)
def box207_gram5_run0 : Option (Grid 12) := box207_gram5_run0Rows.map Grid.ofRows
theorem box207_gram5_run0_eq : (box207_gram4_left.bind (run (encodedSigns sides) 5 0x43515341504140317310)) = box207_gram5_run0 := by decide +kernel

theorem box207_gram5_run : box207_gram4_left.bind (run (encodedSigns sides) 5 0x43515341504140317310) = box207_gram5_run0 :=
  box207_gram5_run0_eq

def box207_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box207_gram5_run0 0 0 3 5 (-143064669510148) false).map Grid.toRows)
def box207_gram5_left : Option (Grid 12) := box207_gram5_leftRows.map Grid.ofRows
theorem box207_gram5_left_eq : splitChild? (encodedSigns sides) box207_gram5_run0 0 0 3 5 (-143064669510148) false = box207_gram5_left := by decide +kernel

def box207_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box207_gram5_run0 0 0 3 5 (-143064669510148) true).map Grid.toRows)
def box207_gram5_right : Option (Grid 12) := box207_gram5_rightRows.map Grid.ofRows
theorem box207_gram5_right_eq : splitChild? (encodedSigns sides) box207_gram5_run0 0 0 3 5 (-143064669510148) true = box207_gram5_right := by decide +kernel

def box207_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box207_gram5_right.bind (run (encodedSigns sides) 8 0xb1868195948563947143708286729681738163817631843164316394a89391837143867296817381873176316431759081958095a9859485a8938493918390838053714373816381504187318431409781958095a98594857154b893849391839853915375439143))).map Grid.toRows)
def box207_gram9_run0 : Option (Grid 12) := box207_gram9_run0Rows.map Grid.ofRows
theorem box207_gram9_run0_eq : (box207_gram5_right.bind (run (encodedSigns sides) 8 0xb1868195948563947143708286729681738163817631843164316394a89391837143867296817381873176316431759081958095a9859485a8938493918390838053714373816381504187318431409781958095a98594857154b893849391839853915375439143)) = box207_gram9_run0 := by decide +kernel

def box207_gram9_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box207_gram9_run0.bind (run (encodedSigns sides) 8 0xb1868195948563947143708286729681738163817631843164316394a89391837143867296817381873176316431759081958095a9859485a8938493918390838053714373816381504187318431409781958095a9859485))).map Grid.toRows)
def box207_gram9_run8 : Option (Grid 12) := box207_gram9_run8Rows.map Grid.ofRows
theorem box207_gram9_run8_eq : (box207_gram9_run0.bind (run (encodedSigns sides) 8 0xb1868195948563947143708286729681738163817631843164316394a89391837143867296817381873176316431759081958095a9859485a8938493918390838053714373816381504187318431409781958095a9859485)) = box207_gram9_run8 := by decide +kernel

def box207_gram9_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box207_gram9_run8.bind (run (encodedSigns sides) 8 0xb1868195948563947143708286729681738163817631843164316394a89391837143867296817381873176316431759081958095a9859485a8938493918390838053714373816381))).map Grid.toRows)
def box207_gram9_run16 : Option (Grid 12) := box207_gram9_run16Rows.map Grid.ofRows
theorem box207_gram9_run16_eq : (box207_gram9_run8.bind (run (encodedSigns sides) 8 0xb1868195948563947143708286729681738163817631843164316394a89391837143867296817381873176316431759081958095a9859485a8938493918390838053714373816381)) = box207_gram9_run16 := by decide +kernel

def box207_gram9_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box207_gram9_run16.bind (run (encodedSigns sides) 8 0xb1868195948563947143708286729681738163817631843164316394a89391837143867296817381873176316431759081958095a9859485))).map Grid.toRows)
def box207_gram9_run24 : Option (Grid 12) := box207_gram9_run24Rows.map Grid.ofRows
theorem box207_gram9_run24_eq : (box207_gram9_run16.bind (run (encodedSigns sides) 8 0xb1868195948563947143708286729681738163817631843164316394a89391837143867296817381873176316431759081958095a9859485)) = box207_gram9_run24 := by decide +kernel

def box207_gram9_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box207_gram9_run24.bind (run (encodedSigns sides) 8 0xb1868195948563947143708286729681738163817631843164316394a89391837143867296817381))).map Grid.toRows)
def box207_gram9_run32 : Option (Grid 12) := box207_gram9_run32Rows.map Grid.ofRows
theorem box207_gram9_run32_eq : (box207_gram9_run24.bind (run (encodedSigns sides) 8 0xb1868195948563947143708286729681738163817631843164316394a89391837143867296817381)) = box207_gram9_run32 := by decide +kernel

def box207_gram9_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box207_gram9_run32.bind (run (encodedSigns sides) 8 0xb18681959485639471437082867296817381638176318431))).map Grid.toRows)
def box207_gram9_run40 : Option (Grid 12) := box207_gram9_run40Rows.map Grid.ofRows
theorem box207_gram9_run40_eq : (box207_gram9_run32.bind (run (encodedSigns sides) 8 0xb18681959485639471437082867296817381638176318431)) = box207_gram9_run40 := by decide +kernel

def box207_gram9_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box207_gram9_run40.bind (run (encodedSigns sides) 4 0xb186819594856394))).map Grid.toRows)
def box207_gram9_run48 : Option (Grid 12) := box207_gram9_run48Rows.map Grid.ofRows
theorem box207_gram9_run48_eq : (box207_gram9_run40.bind (run (encodedSigns sides) 4 0xb186819594856394)) = box207_gram9_run48 := by decide +kernel

theorem box207_gram9_run : box207_gram5_right.bind (run (encodedSigns sides) 52 0xb1868195948563947143708286729681738163817631843164316394a89391837143867296817381873176316431759081958095a9859485a8938493918390838053714373816381504187318431409781958095a98594857154b893849391839853915375439143) = box207_gram9_run48 :=
  run_from_eq (encodedSigns sides) 8 44 0xb1868195948563947143708286729681738163817631843164316394a89391837143867296817381873176316431759081958095a9859485a8938493918390838053714373816381504187318431409781958095a98594857154b893849391839853915375439143 box207_gram9_run0_eq (run_from_eq (encodedSigns sides) 8 36 0xb1868195948563947143708286729681738163817631843164316394a89391837143867296817381873176316431759081958095a9859485a8938493918390838053714373816381504187318431409781958095a9859485 box207_gram9_run8_eq (run_from_eq (encodedSigns sides) 8 28 0xb1868195948563947143708286729681738163817631843164316394a89391837143867296817381873176316431759081958095a9859485a8938493918390838053714373816381 box207_gram9_run16_eq (run_from_eq (encodedSigns sides) 8 20 0xb1868195948563947143708286729681738163817631843164316394a89391837143867296817381873176316431759081958095a9859485 box207_gram9_run24_eq (run_from_eq (encodedSigns sides) 8 12 0xb1868195948563947143708286729681738163817631843164316394a89391837143867296817381 box207_gram9_run32_eq (run_from_eq (encodedSigns sides) 8 4 0xb18681959485639471437082867296817381638176318431 box207_gram9_run40_eq (box207_gram9_run48_eq))))))

def box207_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box207_gram9_run48 0 0 1 3 (33781386497289) false).map Grid.toRows)
def box207_gram9_left : Option (Grid 12) := box207_gram9_leftRows.map Grid.ofRows
theorem box207_gram9_left_eq : splitChild? (encodedSigns sides) box207_gram9_run48 0 0 1 3 (33781386497289) false = box207_gram9_left := by decide +kernel

def box207_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box207_gram9_run48 0 0 1 3 (33781386497289) true).map Grid.toRows)
def box207_gram9_right : Option (Grid 12) := box207_gram9_rightRows.map Grid.ofRows
theorem box207_gram9_right_eq : splitChild? (encodedSigns sides) box207_gram9_run48 0 0 1 3 (33781386497289) true = box207_gram9_right := by decide +kernel

def box207_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box207_gram3_right.bind (run (encodedSigns sides) 1 0x9853))).map Grid.toRows)
def box207_gram19_run0 : Option (Grid 12) := box207_gram19_run0Rows.map Grid.ofRows
theorem box207_gram19_run0_eq : (box207_gram3_right.bind (run (encodedSigns sides) 1 0x9853)) = box207_gram19_run0 := by decide +kernel

theorem box207_gram19_run : box207_gram3_right.bind (run (encodedSigns sides) 1 0x9853) = box207_gram19_run0 :=
  box207_gram19_run0_eq

def box207_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box207_gram19_run0 0 0 1 3 (40272071911658) false).map Grid.toRows)
def box207_gram19_left : Option (Grid 12) := box207_gram19_leftRows.map Grid.ofRows
theorem box207_gram19_left_eq : splitChild? (encodedSigns sides) box207_gram19_run0 0 0 1 3 (40272071911658) false = box207_gram19_left := by decide +kernel

def box207_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box207_gram19_run0 0 0 1 3 (40272071911658) true).map Grid.toRows)
def box207_gram19_right : Option (Grid 12) := box207_gram19_rightRows.map Grid.ofRows
theorem box207_gram19_right_eq : splitChild? (encodedSigns sides) box207_gram19_run0 0 0 1 3 (40272071911658) true = box207_gram19_right := by decide +kernel

theorem box207_gram42_run : box207_gram0_right.bind (run (encodedSigns sides) 0 0x0) = box207_gram0_right :=
  run_from_zero (encodedSigns sides) 0 box207_gram0_right

def box207_gram42_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box207_gram0_right 0 0 1 3 (113019937413244) false).map Grid.toRows)
def box207_gram42_left : Option (Grid 12) := box207_gram42_leftRows.map Grid.ofRows
theorem box207_gram42_left_eq : splitChild? (encodedSigns sides) box207_gram0_right 0 0 1 3 (113019937413244) false = box207_gram42_left := by decide +kernel

def box207_gram42_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box207_gram0_right 0 0 1 3 (113019937413244) true).map Grid.toRows)
def box207_gram42_right : Option (Grid 12) := box207_gram42_rightRows.map Grid.ofRows
theorem box207_gram42_right_eq : splitChild? (encodedSigns sides) box207_gram0_right 0 0 1 3 (113019937413244) true = box207_gram42_right := by decide +kernel

theorem box207_gram43_run : box207_gram42_left.bind (run (encodedSigns sides) 0 0x0) = box207_gram42_left :=
  run_from_zero (encodedSigns sides) 0 box207_gram42_left

def box207_gram43_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box207_gram42_left 0 0 3 5 (-70785939697828) false).map Grid.toRows)
def box207_gram43_left : Option (Grid 12) := box207_gram43_leftRows.map Grid.ofRows
theorem box207_gram43_left_eq : splitChild? (encodedSigns sides) box207_gram42_left 0 0 3 5 (-70785939697828) false = box207_gram43_left := by decide +kernel

def box207_gram43_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box207_gram42_left 0 0 3 5 (-70785939697828) true).map Grid.toRows)
def box207_gram43_right : Option (Grid 12) := box207_gram43_rightRows.map Grid.ofRows
theorem box207_gram43_right_eq : splitChild? (encodedSigns sides) box207_gram42_left 0 0 3 5 (-70785939697828) true = box207_gram43_right := by decide +kernel

theorem box207_gram44_run : box207_gram43_left.bind (run (encodedSigns sides) 0 0x0) = box207_gram43_left :=
  run_from_zero (encodedSigns sides) 0 box207_gram43_left

def box207_gram44_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box207_gram43_left 0 0 1 3 (70155319248082) false).map Grid.toRows)
def box207_gram44_left : Option (Grid 12) := box207_gram44_leftRows.map Grid.ofRows
theorem box207_gram44_left_eq : splitChild? (encodedSigns sides) box207_gram43_left 0 0 1 3 (70155319248082) false = box207_gram44_left := by decide +kernel

def box207_gram44_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box207_gram43_left 0 0 1 3 (70155319248082) true).map Grid.toRows)
def box207_gram44_right : Option (Grid 12) := box207_gram44_rightRows.map Grid.ofRows
theorem box207_gram44_right_eq : splitChild? (encodedSigns sides) box207_gram43_left 0 0 1 3 (70155319248082) true = box207_gram44_right := by decide +kernel

def box207_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box207_gram44_left.bind (run (encodedSigns sides) 2 0x73106310))).map Grid.toRows)
def box207_gram45_run0 : Option (Grid 12) := box207_gram45_run0Rows.map Grid.ofRows
theorem box207_gram45_run0_eq : (box207_gram44_left.bind (run (encodedSigns sides) 2 0x73106310)) = box207_gram45_run0 := by decide +kernel

theorem box207_gram45_run : box207_gram44_left.bind (run (encodedSigns sides) 2 0x73106310) = box207_gram45_run0 :=
  box207_gram45_run0_eq

def box207_gram45_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box207_gram45_run0 0 0 3 5 (-92533559005282) false).map Grid.toRows)
def box207_gram45_left : Option (Grid 12) := box207_gram45_leftRows.map Grid.ofRows
theorem box207_gram45_left_eq : splitChild? (encodedSigns sides) box207_gram45_run0 0 0 3 5 (-92533559005282) false = box207_gram45_left := by decide +kernel

def box207_gram45_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box207_gram45_run0 0 0 3 5 (-92533559005282) true).map Grid.toRows)
def box207_gram45_right : Option (Grid 12) := box207_gram45_rightRows.map Grid.ofRows
theorem box207_gram45_right_eq : splitChild? (encodedSigns sides) box207_gram45_run0 0 0 3 5 (-92533559005282) true = box207_gram45_right := by decide +kernel

def box207_gram60_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box207_gram44_right.bind (run (encodedSigns sides) 2 0x63813281))).map Grid.toRows)
def box207_gram60_run0 : Option (Grid 12) := box207_gram60_run0Rows.map Grid.ofRows
theorem box207_gram60_run0_eq : (box207_gram44_right.bind (run (encodedSigns sides) 2 0x63813281)) = box207_gram60_run0 := by decide +kernel

theorem box207_gram60_run : box207_gram44_right.bind (run (encodedSigns sides) 2 0x63813281) = box207_gram60_run0 :=
  box207_gram60_run0_eq

def box207_gram60_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box207_gram60_run0 0 0 3 5 (-92533559005282) false).map Grid.toRows)
def box207_gram60_left : Option (Grid 12) := box207_gram60_leftRows.map Grid.ofRows
theorem box207_gram60_left_eq : splitChild? (encodedSigns sides) box207_gram60_run0 0 0 3 5 (-92533559005282) false = box207_gram60_left := by decide +kernel

def box207_gram60_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box207_gram60_run0 0 0 3 5 (-92533559005282) true).map Grid.toRows)
def box207_gram60_right : Option (Grid 12) := box207_gram60_rightRows.map Grid.ofRows
theorem box207_gram60_right_eq : splitChild? (encodedSigns sides) box207_gram60_run0 0 0 3 5 (-92533559005282) true = box207_gram60_right := by decide +kernel

end LinePackings.Certificates.Direct.TwelveMotion.Row30768
