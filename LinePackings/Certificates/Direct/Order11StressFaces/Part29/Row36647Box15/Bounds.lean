module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Data

public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 36647 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box36647_15_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row36647Pattern row36647Cuts (200665709920282, 201095574986278)))).map Grid.toRows)
def box36647_15_start : Option (Grid 11) := box36647_15_startRows.map Grid.ofRows
theorem box36647_15_start_eq : (some (angleStart row36647Pattern row36647Cuts (200665709920282, 201095574986278))) = box36647_15_start := by decide +kernel

def box36647_15_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_start.bind (run row36647Orientation.signs 3 0x927663723270))).map Grid.toRows)
def box36647_15_gram0_run0 : Option (Grid 11) := box36647_15_gram0_run0Rows.map Grid.ofRows
theorem box36647_15_gram0_run0_eq : (box36647_15_start.bind (run row36647Orientation.signs 3 0x927663723270)) = box36647_15_gram0_run0 := by decide +kernel

theorem box36647_15_gram0_run : box36647_15_start.bind (run row36647Orientation.signs 3 0x927663723270) = box36647_15_gram0_run0 :=
  box36647_15_gram0_run0_eq

def box36647_15_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram0_run0 0 0 4 5 (102866451440838) false).map Grid.toRows)
def box36647_15_gram0_left : Option (Grid 11) := box36647_15_gram0_leftRows.map Grid.ofRows
theorem box36647_15_gram0_left_eq : splitChild? row36647Orientation.signs box36647_15_gram0_run0 0 0 4 5 (102866451440838) false = box36647_15_gram0_left := by decide +kernel

def box36647_15_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram0_run0 0 0 4 5 (102866451440838) true).map Grid.toRows)
def box36647_15_gram0_right : Option (Grid 11) := box36647_15_gram0_rightRows.map Grid.ofRows
theorem box36647_15_gram0_right_eq : splitChild? row36647Orientation.signs box36647_15_gram0_run0 0 0 4 5 (102866451440838) true = box36647_15_gram0_right := by decide +kernel

theorem box36647_15_gram1_run : box36647_15_gram0_left.bind (run row36647Orientation.signs 0 0x0) = box36647_15_gram0_left :=
  run_from_zero row36647Orientation.signs 0 box36647_15_gram0_left

def box36647_15_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram0_left 0 0 4 6 (-102866451440838) false).map Grid.toRows)
def box36647_15_gram1_left : Option (Grid 11) := box36647_15_gram1_leftRows.map Grid.ofRows
theorem box36647_15_gram1_left_eq : splitChild? row36647Orientation.signs box36647_15_gram0_left 0 0 4 6 (-102866451440838) false = box36647_15_gram1_left := by decide +kernel

def box36647_15_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram0_left 0 0 4 6 (-102866451440838) true).map Grid.toRows)
def box36647_15_gram1_right : Option (Grid 11) := box36647_15_gram1_rightRows.map Grid.ofRows
theorem box36647_15_gram1_right_eq : splitChild? row36647Orientation.signs box36647_15_gram0_left 0 0 4 6 (-102866451440838) true = box36647_15_gram1_right := by decide +kernel

theorem box36647_15_gram2_run : box36647_15_gram1_left.bind (run row36647Orientation.signs 0 0x0) = box36647_15_gram1_left :=
  run_from_zero row36647Orientation.signs 0 box36647_15_gram1_left

def box36647_15_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram1_left 0 0 5 6 (102866451440838) false).map Grid.toRows)
def box36647_15_gram2_left : Option (Grid 11) := box36647_15_gram2_leftRows.map Grid.ofRows
theorem box36647_15_gram2_left_eq : splitChild? row36647Orientation.signs box36647_15_gram1_left 0 0 5 6 (102866451440838) false = box36647_15_gram2_left := by decide +kernel

def box36647_15_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram1_left 0 0 5 6 (102866451440838) true).map Grid.toRows)
def box36647_15_gram2_right : Option (Grid 11) := box36647_15_gram2_rightRows.map Grid.ofRows
theorem box36647_15_gram2_right_eq : splitChild? row36647Orientation.signs box36647_15_gram1_left 0 0 5 6 (102866451440838) true = box36647_15_gram2_right := by decide +kernel

def box36647_15_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram2_left.bind (run row36647Orientation.signs 2 0xa2656152))).map Grid.toRows)
def box36647_15_gram3_run0 : Option (Grid 11) := box36647_15_gram3_run0Rows.map Grid.ofRows
theorem box36647_15_gram3_run0_eq : (box36647_15_gram2_left.bind (run row36647Orientation.signs 2 0xa2656152)) = box36647_15_gram3_run0 := by decide +kernel

theorem box36647_15_gram3_run : box36647_15_gram2_left.bind (run row36647Orientation.signs 2 0xa2656152) = box36647_15_gram3_run0 :=
  box36647_15_gram3_run0_eq

def box36647_15_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram3_run0 0 0 4 5 (53751889668118) false).map Grid.toRows)
def box36647_15_gram3_left : Option (Grid 11) := box36647_15_gram3_leftRows.map Grid.ofRows
theorem box36647_15_gram3_left_eq : splitChild? row36647Orientation.signs box36647_15_gram3_run0 0 0 4 5 (53751889668118) false = box36647_15_gram3_left := by decide +kernel

def box36647_15_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram3_run0 0 0 4 5 (53751889668118) true).map Grid.toRows)
def box36647_15_gram3_right : Option (Grid 11) := box36647_15_gram3_rightRows.map Grid.ofRows
theorem box36647_15_gram3_right_eq : splitChild? row36647Orientation.signs box36647_15_gram3_run0 0 0 4 5 (53751889668118) true = box36647_15_gram3_right := by decide +kernel

theorem box36647_15_gram4_run : box36647_15_gram3_left.bind (run row36647Orientation.signs 0 0x0) = box36647_15_gram3_left :=
  run_from_zero row36647Orientation.signs 0 box36647_15_gram3_left

def box36647_15_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram3_left 0 0 4 6 (-151981013213558) false).map Grid.toRows)
def box36647_15_gram4_left : Option (Grid 11) := box36647_15_gram4_leftRows.map Grid.ofRows
theorem box36647_15_gram4_left_eq : splitChild? row36647Orientation.signs box36647_15_gram3_left 0 0 4 6 (-151981013213558) false = box36647_15_gram4_left := by decide +kernel

def box36647_15_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram3_left 0 0 4 6 (-151981013213558) true).map Grid.toRows)
def box36647_15_gram4_right : Option (Grid 11) := box36647_15_gram4_rightRows.map Grid.ofRows
theorem box36647_15_gram4_right_eq : splitChild? row36647Orientation.signs box36647_15_gram3_left 0 0 4 6 (-151981013213558) true = box36647_15_gram4_right := by decide +kernel

def box36647_15_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram4_left.bind (run row36647Orientation.signs 1 0x8694))).map Grid.toRows)
def box36647_15_gram5_run0 : Option (Grid 11) := box36647_15_gram5_run0Rows.map Grid.ofRows
theorem box36647_15_gram5_run0_eq : (box36647_15_gram4_left.bind (run row36647Orientation.signs 1 0x8694)) = box36647_15_gram5_run0 := by decide +kernel

theorem box36647_15_gram5_run : box36647_15_gram4_left.bind (run row36647Orientation.signs 1 0x8694) = box36647_15_gram5_run0 :=
  box36647_15_gram5_run0_eq

def box36647_15_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram5_run0 0 0 5 6 (53751889668118) false).map Grid.toRows)
def box36647_15_gram5_left : Option (Grid 11) := box36647_15_gram5_leftRows.map Grid.ofRows
theorem box36647_15_gram5_left_eq : splitChild? row36647Orientation.signs box36647_15_gram5_run0 0 0 5 6 (53751889668118) false = box36647_15_gram5_left := by decide +kernel

def box36647_15_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram5_run0 0 0 5 6 (53751889668118) true).map Grid.toRows)
def box36647_15_gram5_right : Option (Grid 11) := box36647_15_gram5_rightRows.map Grid.ofRows
theorem box36647_15_gram5_right_eq : splitChild? row36647Orientation.signs box36647_15_gram5_run0 0 0 5 6 (53751889668118) true = box36647_15_gram5_right := by decide +kernel

theorem box36647_15_gram29_run : box36647_15_gram5_right.bind (run row36647Orientation.signs 0 0x0) = box36647_15_gram5_right :=
  run_from_zero row36647Orientation.signs 0 box36647_15_gram5_right

def box36647_15_gram29_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram5_right 0 0 4 5 (29194608781758) false).map Grid.toRows)
def box36647_15_gram29_left : Option (Grid 11) := box36647_15_gram29_leftRows.map Grid.ofRows
theorem box36647_15_gram29_left_eq : splitChild? row36647Orientation.signs box36647_15_gram5_right 0 0 4 5 (29194608781758) false = box36647_15_gram29_left := by decide +kernel

def box36647_15_gram29_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram5_right 0 0 4 5 (29194608781758) true).map Grid.toRows)
def box36647_15_gram29_right : Option (Grid 11) := box36647_15_gram29_rightRows.map Grid.ofRows
theorem box36647_15_gram29_right_eq : splitChild? row36647Orientation.signs box36647_15_gram5_right 0 0 4 5 (29194608781758) true = box36647_15_gram29_right := by decide +kernel

def box36647_15_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram29_left.bind (run row36647Orientation.signs 2 0x9154a451))).map Grid.toRows)
def box36647_15_gram30_run0 : Option (Grid 11) := box36647_15_gram30_run0Rows.map Grid.ofRows
theorem box36647_15_gram30_run0_eq : (box36647_15_gram29_left.bind (run row36647Orientation.signs 2 0x9154a451)) = box36647_15_gram30_run0 := by decide +kernel

theorem box36647_15_gram30_run : box36647_15_gram29_left.bind (run row36647Orientation.signs 2 0x9154a451) = box36647_15_gram30_run0 :=
  box36647_15_gram30_run0_eq

def box36647_15_gram30_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram30_run0 0 0 4 6 (-176538294099918) false).map Grid.toRows)
def box36647_15_gram30_left : Option (Grid 11) := box36647_15_gram30_leftRows.map Grid.ofRows
theorem box36647_15_gram30_left_eq : splitChild? row36647Orientation.signs box36647_15_gram30_run0 0 0 4 6 (-176538294099918) false = box36647_15_gram30_left := by decide +kernel

def box36647_15_gram30_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram30_run0 0 0 4 6 (-176538294099918) true).map Grid.toRows)
def box36647_15_gram30_right : Option (Grid 11) := box36647_15_gram30_rightRows.map Grid.ofRows
theorem box36647_15_gram30_right_eq : splitChild? row36647Orientation.signs box36647_15_gram30_run0 0 0 4 6 (-176538294099918) true = box36647_15_gram30_right := by decide +kernel

def box36647_15_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram30_left.bind (run row36647Orientation.signs 4 0x42a621a686946194))).map Grid.toRows)
def box36647_15_gram31_run0 : Option (Grid 11) := box36647_15_gram31_run0Rows.map Grid.ofRows
theorem box36647_15_gram31_run0_eq : (box36647_15_gram30_left.bind (run row36647Orientation.signs 4 0x42a621a686946194)) = box36647_15_gram31_run0 := by decide +kernel

theorem box36647_15_gram31_run : box36647_15_gram30_left.bind (run row36647Orientation.signs 4 0x42a621a686946194) = box36647_15_gram31_run0 :=
  box36647_15_gram31_run0_eq

def box36647_15_gram31_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram31_run0 0 0 5 6 (78309170554478) false).map Grid.toRows)
def box36647_15_gram31_left : Option (Grid 11) := box36647_15_gram31_leftRows.map Grid.ofRows
theorem box36647_15_gram31_left_eq : splitChild? row36647Orientation.signs box36647_15_gram31_run0 0 0 5 6 (78309170554478) false = box36647_15_gram31_left := by decide +kernel

def box36647_15_gram31_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram31_run0 0 0 5 6 (78309170554478) true).map Grid.toRows)
def box36647_15_gram31_right : Option (Grid 11) := box36647_15_gram31_rightRows.map Grid.ofRows
theorem box36647_15_gram31_right_eq : splitChild? row36647Orientation.signs box36647_15_gram31_run0 0 0 5 6 (78309170554478) true = box36647_15_gram31_right := by decide +kernel

def box36647_15_gram56_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram30_right.bind (run row36647Orientation.signs 5 0xa45242a621a642656194))).map Grid.toRows)
def box36647_15_gram56_run0 : Option (Grid 11) := box36647_15_gram56_run0Rows.map Grid.ofRows
theorem box36647_15_gram56_run0_eq : (box36647_15_gram30_right.bind (run row36647Orientation.signs 5 0xa45242a621a642656194)) = box36647_15_gram56_run0 := by decide +kernel

theorem box36647_15_gram56_run : box36647_15_gram30_right.bind (run row36647Orientation.signs 5 0xa45242a621a642656194) = box36647_15_gram56_run0 :=
  box36647_15_gram56_run0_eq

def box36647_15_gram56_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram56_run0 0 0 5 6 (78309170554478) false).map Grid.toRows)
def box36647_15_gram56_left : Option (Grid 11) := box36647_15_gram56_leftRows.map Grid.ofRows
theorem box36647_15_gram56_left_eq : splitChild? row36647Orientation.signs box36647_15_gram56_run0 0 0 5 6 (78309170554478) false = box36647_15_gram56_left := by decide +kernel

def box36647_15_gram56_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram56_run0 0 0 5 6 (78309170554478) true).map Grid.toRows)
def box36647_15_gram56_right : Option (Grid 11) := box36647_15_gram56_rightRows.map Grid.ofRows
theorem box36647_15_gram56_right_eq : splitChild? row36647Orientation.signs box36647_15_gram56_run0 0 0 5 6 (78309170554478) true = box36647_15_gram56_right := by decide +kernel

theorem box36647_15_gram85_run : box36647_15_gram29_right.bind (run row36647Orientation.signs 0 0x0) = box36647_15_gram29_right :=
  run_from_zero row36647Orientation.signs 0 box36647_15_gram29_right

def box36647_15_gram85_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram29_right 0 0 4 6 (-176538294099918) false).map Grid.toRows)
def box36647_15_gram85_left : Option (Grid 11) := box36647_15_gram85_leftRows.map Grid.ofRows
theorem box36647_15_gram85_left_eq : splitChild? row36647Orientation.signs box36647_15_gram29_right 0 0 4 6 (-176538294099918) false = box36647_15_gram85_left := by decide +kernel

def box36647_15_gram85_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram29_right 0 0 4 6 (-176538294099918) true).map Grid.toRows)
def box36647_15_gram85_right : Option (Grid 11) := box36647_15_gram85_rightRows.map Grid.ofRows
theorem box36647_15_gram85_right_eq : splitChild? row36647Orientation.signs box36647_15_gram29_right 0 0 4 6 (-176538294099918) true = box36647_15_gram85_right := by decide +kernel

def box36647_15_gram86_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram85_left.bind (run row36647Orientation.signs 6 0x6194915442a6a49686949564))).map Grid.toRows)
def box36647_15_gram86_run0 : Option (Grid 11) := box36647_15_gram86_run0Rows.map Grid.ofRows
theorem box36647_15_gram86_run0_eq : (box36647_15_gram85_left.bind (run row36647Orientation.signs 6 0x6194915442a6a49686949564)) = box36647_15_gram86_run0 := by decide +kernel

theorem box36647_15_gram86_run : box36647_15_gram85_left.bind (run row36647Orientation.signs 6 0x6194915442a6a49686949564) = box36647_15_gram86_run0 :=
  box36647_15_gram86_run0_eq

def box36647_15_gram86_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram86_run0 0 0 5 6 (78309170554478) false).map Grid.toRows)
def box36647_15_gram86_left : Option (Grid 11) := box36647_15_gram86_leftRows.map Grid.ofRows
theorem box36647_15_gram86_left_eq : splitChild? row36647Orientation.signs box36647_15_gram86_run0 0 0 5 6 (78309170554478) false = box36647_15_gram86_left := by decide +kernel

def box36647_15_gram86_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram86_run0 0 0 5 6 (78309170554478) true).map Grid.toRows)
def box36647_15_gram86_right : Option (Grid 11) := box36647_15_gram86_rightRows.map Grid.ofRows
theorem box36647_15_gram86_right_eq : splitChild? row36647Orientation.signs box36647_15_gram86_run0 0 0 5 6 (78309170554478) true = box36647_15_gram86_right := by decide +kernel

def box36647_15_gram106_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram86_right.bind (run row36647Orientation.signs 2 0x21a6a265))).map Grid.toRows)
def box36647_15_gram106_run0 : Option (Grid 11) := box36647_15_gram106_run0Rows.map Grid.ofRows
theorem box36647_15_gram106_run0_eq : (box36647_15_gram86_right.bind (run row36647Orientation.signs 2 0x21a6a265)) = box36647_15_gram106_run0 := by decide +kernel

theorem box36647_15_gram106_run : box36647_15_gram86_right.bind (run row36647Orientation.signs 2 0x21a6a265) = box36647_15_gram106_run0 :=
  box36647_15_gram106_run0_eq

def box36647_15_gram106_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram106_run0 0 0 4 5 (41473249224938) false).map Grid.toRows)
def box36647_15_gram106_left : Option (Grid 11) := box36647_15_gram106_leftRows.map Grid.ofRows
theorem box36647_15_gram106_left_eq : splitChild? row36647Orientation.signs box36647_15_gram106_run0 0 0 4 5 (41473249224938) false = box36647_15_gram106_left := by decide +kernel

def box36647_15_gram106_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram106_run0 0 0 4 5 (41473249224938) true).map Grid.toRows)
def box36647_15_gram106_right : Option (Grid 11) := box36647_15_gram106_rightRows.map Grid.ofRows
theorem box36647_15_gram106_right_eq : splitChild? row36647Orientation.signs box36647_15_gram106_run0 0 0 4 5 (41473249224938) true = box36647_15_gram106_right := by decide +kernel

def box36647_15_gram156_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram4_right.bind (run row36647Orientation.signs 5 0x21a66194915442a69564))).map Grid.toRows)
def box36647_15_gram156_run0 : Option (Grid 11) := box36647_15_gram156_run0Rows.map Grid.ofRows
theorem box36647_15_gram156_run0_eq : (box36647_15_gram4_right.bind (run row36647Orientation.signs 5 0x21a66194915442a69564)) = box36647_15_gram156_run0 := by decide +kernel

theorem box36647_15_gram156_run : box36647_15_gram4_right.bind (run row36647Orientation.signs 5 0x21a66194915442a69564) = box36647_15_gram156_run0 :=
  box36647_15_gram156_run0_eq

def box36647_15_gram156_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram156_run0 0 0 5 6 (53751889668118) false).map Grid.toRows)
def box36647_15_gram156_left : Option (Grid 11) := box36647_15_gram156_leftRows.map Grid.ofRows
theorem box36647_15_gram156_left_eq : splitChild? row36647Orientation.signs box36647_15_gram156_run0 0 0 5 6 (53751889668118) false = box36647_15_gram156_left := by decide +kernel

def box36647_15_gram156_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram156_run0 0 0 5 6 (53751889668118) true).map Grid.toRows)
def box36647_15_gram156_right : Option (Grid 11) := box36647_15_gram156_rightRows.map Grid.ofRows
theorem box36647_15_gram156_right_eq : splitChild? row36647Orientation.signs box36647_15_gram156_run0 0 0 5 6 (53751889668118) true = box36647_15_gram156_right := by decide +kernel

def box36647_15_gram166_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram156_right.bind (run row36647Orientation.signs 4 0x21a6a26542656152))).map Grid.toRows)
def box36647_15_gram166_run0 : Option (Grid 11) := box36647_15_gram166_run0Rows.map Grid.ofRows
theorem box36647_15_gram166_run0_eq : (box36647_15_gram156_right.bind (run row36647Orientation.signs 4 0x21a6a26542656152)) = box36647_15_gram166_run0 := by decide +kernel

theorem box36647_15_gram166_run : box36647_15_gram156_right.bind (run row36647Orientation.signs 4 0x21a6a26542656152) = box36647_15_gram166_run0 :=
  box36647_15_gram166_run0_eq

def box36647_15_gram166_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram166_run0 0 0 4 5 (29194608781758) false).map Grid.toRows)
def box36647_15_gram166_left : Option (Grid 11) := box36647_15_gram166_leftRows.map Grid.ofRows
theorem box36647_15_gram166_left_eq : splitChild? row36647Orientation.signs box36647_15_gram166_run0 0 0 4 5 (29194608781758) false = box36647_15_gram166_left := by decide +kernel

def box36647_15_gram166_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram166_run0 0 0 4 5 (29194608781758) true).map Grid.toRows)
def box36647_15_gram166_right : Option (Grid 11) := box36647_15_gram166_rightRows.map Grid.ofRows
theorem box36647_15_gram166_right_eq : splitChild? row36647Orientation.signs box36647_15_gram166_run0 0 0 4 5 (29194608781758) true = box36647_15_gram166_right := by decide +kernel

def box36647_15_gram167_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram166_left.bind (run row36647Orientation.signs 3 0x91546152a451))).map Grid.toRows)
def box36647_15_gram167_run0 : Option (Grid 11) := box36647_15_gram167_run0Rows.map Grid.ofRows
theorem box36647_15_gram167_run0_eq : (box36647_15_gram166_left.bind (run row36647Orientation.signs 3 0x91546152a451)) = box36647_15_gram167_run0 := by decide +kernel

theorem box36647_15_gram167_run : box36647_15_gram166_left.bind (run row36647Orientation.signs 3 0x91546152a451) = box36647_15_gram167_run0 :=
  box36647_15_gram167_run0_eq

def box36647_15_gram167_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram167_run0 0 0 4 6 (-127423732327198) false).map Grid.toRows)
def box36647_15_gram167_left : Option (Grid 11) := box36647_15_gram167_leftRows.map Grid.ofRows
theorem box36647_15_gram167_left_eq : splitChild? row36647Orientation.signs box36647_15_gram167_run0 0 0 4 6 (-127423732327198) false = box36647_15_gram167_left := by decide +kernel

def box36647_15_gram167_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram167_run0 0 0 4 6 (-127423732327198) true).map Grid.toRows)
def box36647_15_gram167_right : Option (Grid 11) := box36647_15_gram167_rightRows.map Grid.ofRows
theorem box36647_15_gram167_right_eq : splitChild? row36647Orientation.signs box36647_15_gram167_run0 0 0 4 6 (-127423732327198) true = box36647_15_gram167_right := by decide +kernel

def box36647_15_gram168_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram167_left.bind (run row36647Orientation.signs 2 0x21a66194))).map Grid.toRows)
def box36647_15_gram168_run0 : Option (Grid 11) := box36647_15_gram168_run0Rows.map Grid.ofRows
theorem box36647_15_gram168_run0_eq : (box36647_15_gram167_left.bind (run row36647Orientation.signs 2 0x21a66194)) = box36647_15_gram168_run0 := by decide +kernel

theorem box36647_15_gram168_run : box36647_15_gram167_left.bind (run row36647Orientation.signs 2 0x21a66194) = box36647_15_gram168_run0 :=
  box36647_15_gram168_run0_eq

def box36647_15_gram168_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram168_run0 0 0 5 6 (78309170554478) false).map Grid.toRows)
def box36647_15_gram168_left : Option (Grid 11) := box36647_15_gram168_leftRows.map Grid.ofRows
theorem box36647_15_gram168_left_eq : splitChild? row36647Orientation.signs box36647_15_gram168_run0 0 0 5 6 (78309170554478) false = box36647_15_gram168_left := by decide +kernel

def box36647_15_gram168_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram168_run0 0 0 5 6 (78309170554478) true).map Grid.toRows)
def box36647_15_gram168_right : Option (Grid 11) := box36647_15_gram168_rightRows.map Grid.ofRows
theorem box36647_15_gram168_right_eq : splitChild? row36647Orientation.signs box36647_15_gram168_run0 0 0 5 6 (78309170554478) true = box36647_15_gram168_right := by decide +kernel

theorem box36647_15_gram211_run : box36647_15_gram3_right.bind (run row36647Orientation.signs 0 0x0) = box36647_15_gram3_right :=
  run_from_zero row36647Orientation.signs 0 box36647_15_gram3_right

def box36647_15_gram211_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram3_right 0 0 4 6 (-151981013213558) false).map Grid.toRows)
def box36647_15_gram211_left : Option (Grid 11) := box36647_15_gram211_leftRows.map Grid.ofRows
theorem box36647_15_gram211_left_eq : splitChild? row36647Orientation.signs box36647_15_gram3_right 0 0 4 6 (-151981013213558) false = box36647_15_gram211_left := by decide +kernel

def box36647_15_gram211_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram3_right 0 0 4 6 (-151981013213558) true).map Grid.toRows)
def box36647_15_gram211_right : Option (Grid 11) := box36647_15_gram211_rightRows.map Grid.ofRows
theorem box36647_15_gram211_right_eq : splitChild? row36647Orientation.signs box36647_15_gram3_right 0 0 4 6 (-151981013213558) true = box36647_15_gram211_right := by decide +kernel

def box36647_15_gram212_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram211_left.bind (run row36647Orientation.signs 1 0x8694))).map Grid.toRows)
def box36647_15_gram212_run0 : Option (Grid 11) := box36647_15_gram212_run0Rows.map Grid.ofRows
theorem box36647_15_gram212_run0_eq : (box36647_15_gram211_left.bind (run row36647Orientation.signs 1 0x8694)) = box36647_15_gram212_run0 := by decide +kernel

theorem box36647_15_gram212_run : box36647_15_gram211_left.bind (run row36647Orientation.signs 1 0x8694) = box36647_15_gram212_run0 :=
  box36647_15_gram212_run0_eq

def box36647_15_gram212_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram212_run0 0 0 5 6 (53751889668118) false).map Grid.toRows)
def box36647_15_gram212_left : Option (Grid 11) := box36647_15_gram212_leftRows.map Grid.ofRows
theorem box36647_15_gram212_left_eq : splitChild? row36647Orientation.signs box36647_15_gram212_run0 0 0 5 6 (53751889668118) false = box36647_15_gram212_left := by decide +kernel

def box36647_15_gram212_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram212_run0 0 0 5 6 (53751889668118) true).map Grid.toRows)
def box36647_15_gram212_right : Option (Grid 11) := box36647_15_gram212_rightRows.map Grid.ofRows
theorem box36647_15_gram212_right_eq : splitChild? row36647Orientation.signs box36647_15_gram212_run0 0 0 5 6 (53751889668118) true = box36647_15_gram212_right := by decide +kernel

def box36647_15_gram236_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram212_right.bind (run row36647Orientation.signs 1 0xa265))).map Grid.toRows)
def box36647_15_gram236_run0 : Option (Grid 11) := box36647_15_gram236_run0Rows.map Grid.ofRows
theorem box36647_15_gram236_run0_eq : (box36647_15_gram212_right.bind (run row36647Orientation.signs 1 0xa265)) = box36647_15_gram236_run0 := by decide +kernel

theorem box36647_15_gram236_run : box36647_15_gram212_right.bind (run row36647Orientation.signs 1 0xa265) = box36647_15_gram236_run0 :=
  box36647_15_gram236_run0_eq

def box36647_15_gram236_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram236_run0 0 0 4 5 (78309170554478) false).map Grid.toRows)
def box36647_15_gram236_left : Option (Grid 11) := box36647_15_gram236_leftRows.map Grid.ofRows
theorem box36647_15_gram236_left_eq : splitChild? row36647Orientation.signs box36647_15_gram236_run0 0 0 4 5 (78309170554478) false = box36647_15_gram236_left := by decide +kernel

def box36647_15_gram236_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram236_run0 0 0 4 5 (78309170554478) true).map Grid.toRows)
def box36647_15_gram236_right : Option (Grid 11) := box36647_15_gram236_rightRows.map Grid.ofRows
theorem box36647_15_gram236_right_eq : splitChild? row36647Orientation.signs box36647_15_gram236_run0 0 0 4 5 (78309170554478) true = box36647_15_gram236_right := by decide +kernel

theorem box36647_15_gram237_run : box36647_15_gram236_left.bind (run row36647Orientation.signs 0 0x0) = box36647_15_gram236_left :=
  run_from_zero row36647Orientation.signs 0 box36647_15_gram236_left

def box36647_15_gram237_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram236_left 0 0 4 6 (-176538294099918) false).map Grid.toRows)
def box36647_15_gram237_left : Option (Grid 11) := box36647_15_gram237_leftRows.map Grid.ofRows
theorem box36647_15_gram237_left_eq : splitChild? row36647Orientation.signs box36647_15_gram236_left 0 0 4 6 (-176538294099918) false = box36647_15_gram237_left := by decide +kernel

def box36647_15_gram237_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram236_left 0 0 4 6 (-176538294099918) true).map Grid.toRows)
def box36647_15_gram237_right : Option (Grid 11) := box36647_15_gram237_rightRows.map Grid.ofRows
theorem box36647_15_gram237_right_eq : splitChild? row36647Orientation.signs box36647_15_gram236_left 0 0 4 6 (-176538294099918) true = box36647_15_gram237_right := by decide +kernel

def box36647_15_gram238_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram237_left.bind (run row36647Orientation.signs 2 0xa4968694))).map Grid.toRows)
def box36647_15_gram238_run0 : Option (Grid 11) := box36647_15_gram238_run0Rows.map Grid.ofRows
theorem box36647_15_gram238_run0_eq : (box36647_15_gram237_left.bind (run row36647Orientation.signs 2 0xa4968694)) = box36647_15_gram238_run0 := by decide +kernel

theorem box36647_15_gram238_run : box36647_15_gram237_left.bind (run row36647Orientation.signs 2 0xa4968694) = box36647_15_gram238_run0 :=
  box36647_15_gram238_run0_eq

def box36647_15_gram238_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram238_run0 0 0 5 6 (78309170554478) false).map Grid.toRows)
def box36647_15_gram238_left : Option (Grid 11) := box36647_15_gram238_leftRows.map Grid.ofRows
theorem box36647_15_gram238_left_eq : splitChild? row36647Orientation.signs box36647_15_gram238_run0 0 0 5 6 (78309170554478) false = box36647_15_gram238_left := by decide +kernel

def box36647_15_gram238_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram238_run0 0 0 5 6 (78309170554478) true).map Grid.toRows)
def box36647_15_gram238_right : Option (Grid 11) := box36647_15_gram238_rightRows.map Grid.ofRows
theorem box36647_15_gram238_right_eq : splitChild? row36647Orientation.signs box36647_15_gram238_run0 0 0 5 6 (78309170554478) true = box36647_15_gram238_right := by decide +kernel

def box36647_15_gram272_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram238_right.bind (run row36647Orientation.signs 1 0xa265))).map Grid.toRows)
def box36647_15_gram272_run0 : Option (Grid 11) := box36647_15_gram272_run0Rows.map Grid.ofRows
theorem box36647_15_gram272_run0_eq : (box36647_15_gram238_right.bind (run row36647Orientation.signs 1 0xa265)) = box36647_15_gram272_run0 := by decide +kernel

theorem box36647_15_gram272_run : box36647_15_gram238_right.bind (run row36647Orientation.signs 1 0xa265) = box36647_15_gram272_run0 :=
  box36647_15_gram272_run0_eq

def box36647_15_gram272_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram272_run0 0 0 4 5 (66030530111298) false).map Grid.toRows)
def box36647_15_gram272_left : Option (Grid 11) := box36647_15_gram272_leftRows.map Grid.ofRows
theorem box36647_15_gram272_left_eq : splitChild? row36647Orientation.signs box36647_15_gram272_run0 0 0 4 5 (66030530111298) false = box36647_15_gram272_left := by decide +kernel

def box36647_15_gram272_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram272_run0 0 0 4 5 (66030530111298) true).map Grid.toRows)
def box36647_15_gram272_right : Option (Grid 11) := box36647_15_gram272_rightRows.map Grid.ofRows
theorem box36647_15_gram272_right_eq : splitChild? row36647Orientation.signs box36647_15_gram272_run0 0 0 4 5 (66030530111298) true = box36647_15_gram272_right := by decide +kernel

theorem box36647_15_gram324_run : box36647_15_gram236_right.bind (run row36647Orientation.signs 0 0x0) = box36647_15_gram236_right :=
  run_from_zero row36647Orientation.signs 0 box36647_15_gram236_right

def box36647_15_gram324_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram236_right 0 0 4 6 (-176538294099918) false).map Grid.toRows)
def box36647_15_gram324_left : Option (Grid 11) := box36647_15_gram324_leftRows.map Grid.ofRows
theorem box36647_15_gram324_left_eq : splitChild? row36647Orientation.signs box36647_15_gram236_right 0 0 4 6 (-176538294099918) false = box36647_15_gram324_left := by decide +kernel

def box36647_15_gram324_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram236_right 0 0 4 6 (-176538294099918) true).map Grid.toRows)
def box36647_15_gram324_right : Option (Grid 11) := box36647_15_gram324_rightRows.map Grid.ofRows
theorem box36647_15_gram324_right_eq : splitChild? row36647Orientation.signs box36647_15_gram236_right 0 0 4 6 (-176538294099918) true = box36647_15_gram324_right := by decide +kernel

def box36647_15_gram325_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram324_left.bind (run row36647Orientation.signs 2 0xa4968694))).map Grid.toRows)
def box36647_15_gram325_run0 : Option (Grid 11) := box36647_15_gram325_run0Rows.map Grid.ofRows
theorem box36647_15_gram325_run0_eq : (box36647_15_gram324_left.bind (run row36647Orientation.signs 2 0xa4968694)) = box36647_15_gram325_run0 := by decide +kernel

theorem box36647_15_gram325_run : box36647_15_gram324_left.bind (run row36647Orientation.signs 2 0xa4968694) = box36647_15_gram325_run0 :=
  box36647_15_gram325_run0_eq

def box36647_15_gram325_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram325_run0 0 0 5 6 (78309170554478) false).map Grid.toRows)
def box36647_15_gram325_left : Option (Grid 11) := box36647_15_gram325_leftRows.map Grid.ofRows
theorem box36647_15_gram325_left_eq : splitChild? row36647Orientation.signs box36647_15_gram325_run0 0 0 5 6 (78309170554478) false = box36647_15_gram325_left := by decide +kernel

def box36647_15_gram325_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram325_run0 0 0 5 6 (78309170554478) true).map Grid.toRows)
def box36647_15_gram325_right : Option (Grid 11) := box36647_15_gram325_rightRows.map Grid.ofRows
theorem box36647_15_gram325_right_eq : splitChild? row36647Orientation.signs box36647_15_gram325_run0 0 0 5 6 (78309170554478) true = box36647_15_gram325_right := by decide +kernel

def box36647_15_gram326_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram325_left.bind (run row36647Orientation.signs 6 0x82a642a661a5a465a2659564))).map Grid.toRows)
def box36647_15_gram326_run0 : Option (Grid 11) := box36647_15_gram326_run0Rows.map Grid.ofRows
theorem box36647_15_gram326_run0_eq : (box36647_15_gram325_left.bind (run row36647Orientation.signs 6 0x82a642a661a5a465a2659564)) = box36647_15_gram326_run0 := by decide +kernel

theorem box36647_15_gram326_run : box36647_15_gram325_left.bind (run row36647Orientation.signs 6 0x82a642a661a5a465a2659564) = box36647_15_gram326_run0 :=
  box36647_15_gram326_run0_eq

def box36647_15_gram326_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram326_run0 0 0 4 5 (90587810997658) false).map Grid.toRows)
def box36647_15_gram326_left : Option (Grid 11) := box36647_15_gram326_leftRows.map Grid.ofRows
theorem box36647_15_gram326_left_eq : splitChild? row36647Orientation.signs box36647_15_gram326_run0 0 0 4 5 (90587810997658) false = box36647_15_gram326_left := by decide +kernel

def box36647_15_gram326_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram326_run0 0 0 4 5 (90587810997658) true).map Grid.toRows)
def box36647_15_gram326_right : Option (Grid 11) := box36647_15_gram326_rightRows.map Grid.ofRows
theorem box36647_15_gram326_right_eq : splitChild? row36647Orientation.signs box36647_15_gram326_run0 0 0 4 5 (90587810997658) true = box36647_15_gram326_right := by decide +kernel

def box36647_15_gram373_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram325_right.bind (run row36647Orientation.signs 2 0x82a6a265))).map Grid.toRows)
def box36647_15_gram373_run0 : Option (Grid 11) := box36647_15_gram373_run0Rows.map Grid.ofRows
theorem box36647_15_gram373_run0_eq : (box36647_15_gram325_right.bind (run row36647Orientation.signs 2 0x82a6a265)) = box36647_15_gram373_run0 := by decide +kernel

theorem box36647_15_gram373_run : box36647_15_gram325_right.bind (run row36647Orientation.signs 2 0x82a6a265) = box36647_15_gram373_run0 :=
  box36647_15_gram373_run0_eq

def box36647_15_gram373_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram373_run0 0 0 4 5 (90587810997658) false).map Grid.toRows)
def box36647_15_gram373_left : Option (Grid 11) := box36647_15_gram373_leftRows.map Grid.ofRows
theorem box36647_15_gram373_left_eq : splitChild? row36647Orientation.signs box36647_15_gram373_run0 0 0 4 5 (90587810997658) false = box36647_15_gram373_left := by decide +kernel

def box36647_15_gram373_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram373_run0 0 0 4 5 (90587810997658) true).map Grid.toRows)
def box36647_15_gram373_right : Option (Grid 11) := box36647_15_gram373_rightRows.map Grid.ofRows
theorem box36647_15_gram373_right_eq : splitChild? row36647Orientation.signs box36647_15_gram373_run0 0 0 4 5 (90587810997658) true = box36647_15_gram373_right := by decide +kernel

def box36647_15_gram420_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram2_right.bind (run row36647Orientation.signs 1 0x5062))).map Grid.toRows)
def box36647_15_gram420_run0 : Option (Grid 11) := box36647_15_gram420_run0Rows.map Grid.ofRows
theorem box36647_15_gram420_run0_eq : (box36647_15_gram2_right.bind (run row36647Orientation.signs 1 0x5062)) = box36647_15_gram420_run0 := by decide +kernel

theorem box36647_15_gram420_run : box36647_15_gram2_right.bind (run row36647Orientation.signs 1 0x5062) = box36647_15_gram420_run0 :=
  box36647_15_gram420_run0_eq

def box36647_15_gram420_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram420_run0 0 0 4 5 (53751889668118) false).map Grid.toRows)
def box36647_15_gram420_left : Option (Grid 11) := box36647_15_gram420_leftRows.map Grid.ofRows
theorem box36647_15_gram420_left_eq : splitChild? row36647Orientation.signs box36647_15_gram420_run0 0 0 4 5 (53751889668118) false = box36647_15_gram420_left := by decide +kernel

def box36647_15_gram420_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram420_run0 0 0 4 5 (53751889668118) true).map Grid.toRows)
def box36647_15_gram420_right : Option (Grid 11) := box36647_15_gram420_rightRows.map Grid.ofRows
theorem box36647_15_gram420_right_eq : splitChild? row36647Orientation.signs box36647_15_gram420_run0 0 0 4 5 (53751889668118) true = box36647_15_gram420_right := by decide +kernel

theorem box36647_15_gram421_run : box36647_15_gram420_left.bind (run row36647Orientation.signs 0 0x0) = box36647_15_gram420_left :=
  run_from_zero row36647Orientation.signs 0 box36647_15_gram420_left

def box36647_15_gram421_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram420_left 0 0 4 6 (-151981013213558) false).map Grid.toRows)
def box36647_15_gram421_left : Option (Grid 11) := box36647_15_gram421_leftRows.map Grid.ofRows
theorem box36647_15_gram421_left_eq : splitChild? row36647Orientation.signs box36647_15_gram420_left 0 0 4 6 (-151981013213558) false = box36647_15_gram421_left := by decide +kernel

def box36647_15_gram421_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram420_left 0 0 4 6 (-151981013213558) true).map Grid.toRows)
def box36647_15_gram421_right : Option (Grid 11) := box36647_15_gram421_rightRows.map Grid.ofRows
theorem box36647_15_gram421_right_eq : splitChild? row36647Orientation.signs box36647_15_gram420_left 0 0 4 6 (-151981013213558) true = box36647_15_gram421_right := by decide +kernel

def box36647_15_gram422_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram421_left.bind (run row36647Orientation.signs 2 0xa4968694))).map Grid.toRows)
def box36647_15_gram422_run0 : Option (Grid 11) := box36647_15_gram422_run0Rows.map Grid.ofRows
theorem box36647_15_gram422_run0_eq : (box36647_15_gram421_left.bind (run row36647Orientation.signs 2 0xa4968694)) = box36647_15_gram422_run0 := by decide +kernel

theorem box36647_15_gram422_run : box36647_15_gram421_left.bind (run row36647Orientation.signs 2 0xa4968694) = box36647_15_gram422_run0 :=
  box36647_15_gram422_run0_eq

def box36647_15_gram422_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram422_run0 0 0 5 6 (151981013213558) false).map Grid.toRows)
def box36647_15_gram422_left : Option (Grid 11) := box36647_15_gram422_leftRows.map Grid.ofRows
theorem box36647_15_gram422_left_eq : splitChild? row36647Orientation.signs box36647_15_gram422_run0 0 0 5 6 (151981013213558) false = box36647_15_gram422_left := by decide +kernel

def box36647_15_gram422_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram422_run0 0 0 5 6 (151981013213558) true).map Grid.toRows)
def box36647_15_gram422_right : Option (Grid 11) := box36647_15_gram422_rightRows.map Grid.ofRows
theorem box36647_15_gram422_right_eq : splitChild? row36647Orientation.signs box36647_15_gram422_run0 0 0 5 6 (151981013213558) true = box36647_15_gram422_right := by decide +kernel

def box36647_15_gram423_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram422_left.bind (run row36647Orientation.signs 1 0xa265))).map Grid.toRows)
def box36647_15_gram423_run0 : Option (Grid 11) := box36647_15_gram423_run0Rows.map Grid.ofRows
theorem box36647_15_gram423_run0_eq : (box36647_15_gram422_left.bind (run row36647Orientation.signs 1 0xa265)) = box36647_15_gram423_run0 := by decide +kernel

theorem box36647_15_gram423_run : box36647_15_gram422_left.bind (run row36647Orientation.signs 1 0xa265) = box36647_15_gram423_run0 :=
  box36647_15_gram423_run0_eq

def box36647_15_gram423_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram423_run0 0 0 4 5 (29194608781758) false).map Grid.toRows)
def box36647_15_gram423_left : Option (Grid 11) := box36647_15_gram423_leftRows.map Grid.ofRows
theorem box36647_15_gram423_left_eq : splitChild? row36647Orientation.signs box36647_15_gram423_run0 0 0 4 5 (29194608781758) false = box36647_15_gram423_left := by decide +kernel

def box36647_15_gram423_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram423_run0 0 0 4 5 (29194608781758) true).map Grid.toRows)
def box36647_15_gram423_right : Option (Grid 11) := box36647_15_gram423_rightRows.map Grid.ofRows
theorem box36647_15_gram423_right_eq : splitChild? row36647Orientation.signs box36647_15_gram423_run0 0 0 4 5 (29194608781758) true = box36647_15_gram423_right := by decide +kernel

def box36647_15_gram424_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram423_left.bind (run row36647Orientation.signs 1 0xa451))).map Grid.toRows)
def box36647_15_gram424_run0 : Option (Grid 11) := box36647_15_gram424_run0Rows.map Grid.ofRows
theorem box36647_15_gram424_run0_eq : (box36647_15_gram423_left.bind (run row36647Orientation.signs 1 0xa451)) = box36647_15_gram424_run0 := by decide +kernel

theorem box36647_15_gram424_run : box36647_15_gram423_left.bind (run row36647Orientation.signs 1 0xa451) = box36647_15_gram424_run0 :=
  box36647_15_gram424_run0_eq

def box36647_15_gram424_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram424_run0 0 0 4 6 (-176538294099918) false).map Grid.toRows)
def box36647_15_gram424_left : Option (Grid 11) := box36647_15_gram424_leftRows.map Grid.ofRows
theorem box36647_15_gram424_left_eq : splitChild? row36647Orientation.signs box36647_15_gram424_run0 0 0 4 6 (-176538294099918) false = box36647_15_gram424_left := by decide +kernel

def box36647_15_gram424_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram424_run0 0 0 4 6 (-176538294099918) true).map Grid.toRows)
def box36647_15_gram424_right : Option (Grid 11) := box36647_15_gram424_rightRows.map Grid.ofRows
theorem box36647_15_gram424_right_eq : splitChild? row36647Orientation.signs box36647_15_gram424_run0 0 0 4 6 (-176538294099918) true = box36647_15_gram424_right := by decide +kernel

def box36647_15_gram425_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram424_left.bind (run row36647Orientation.signs 3 0x9864a4968694))).map Grid.toRows)
def box36647_15_gram425_run0 : Option (Grid 11) := box36647_15_gram425_run0Rows.map Grid.ofRows
theorem box36647_15_gram425_run0_eq : (box36647_15_gram424_left.bind (run row36647Orientation.signs 3 0x9864a4968694)) = box36647_15_gram425_run0 := by decide +kernel

theorem box36647_15_gram425_run : box36647_15_gram424_left.bind (run row36647Orientation.signs 3 0x9864a4968694) = box36647_15_gram425_run0 :=
  box36647_15_gram425_run0_eq

def box36647_15_gram425_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram425_run0 0 0 5 6 (127423732327198) false).map Grid.toRows)
def box36647_15_gram425_left : Option (Grid 11) := box36647_15_gram425_leftRows.map Grid.ofRows
theorem box36647_15_gram425_left_eq : splitChild? row36647Orientation.signs box36647_15_gram425_run0 0 0 5 6 (127423732327198) false = box36647_15_gram425_left := by decide +kernel

def box36647_15_gram425_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram425_run0 0 0 5 6 (127423732327198) true).map Grid.toRows)
def box36647_15_gram425_right : Option (Grid 11) := box36647_15_gram425_rightRows.map Grid.ofRows
theorem box36647_15_gram425_right_eq : splitChild? row36647Orientation.signs box36647_15_gram425_run0 0 0 5 6 (127423732327198) true = box36647_15_gram425_right := by decide +kernel

def box36647_15_gram472_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram424_right.bind (run row36647Orientation.signs 3 0x6194915442a6))).map Grid.toRows)
def box36647_15_gram472_run0 : Option (Grid 11) := box36647_15_gram472_run0Rows.map Grid.ofRows
theorem box36647_15_gram472_run0_eq : (box36647_15_gram424_right.bind (run row36647Orientation.signs 3 0x6194915442a6)) = box36647_15_gram472_run0 := by decide +kernel

theorem box36647_15_gram472_run : box36647_15_gram424_right.bind (run row36647Orientation.signs 3 0x6194915442a6) = box36647_15_gram472_run0 :=
  box36647_15_gram472_run0_eq

def box36647_15_gram472_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram472_run0 0 0 5 6 (127423732327198) false).map Grid.toRows)
def box36647_15_gram472_left : Option (Grid 11) := box36647_15_gram472_leftRows.map Grid.ofRows
theorem box36647_15_gram472_left_eq : splitChild? row36647Orientation.signs box36647_15_gram472_run0 0 0 5 6 (127423732327198) false = box36647_15_gram472_left := by decide +kernel

def box36647_15_gram472_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram472_run0 0 0 5 6 (127423732327198) true).map Grid.toRows)
def box36647_15_gram472_right : Option (Grid 11) := box36647_15_gram472_rightRows.map Grid.ofRows
theorem box36647_15_gram472_right_eq : splitChild? row36647Orientation.signs box36647_15_gram472_run0 0 0 5 6 (127423732327198) true = box36647_15_gram472_right := by decide +kernel

theorem box36647_15_gram527_run : box36647_15_gram423_right.bind (run row36647Orientation.signs 0 0x0) = box36647_15_gram423_right :=
  run_from_zero row36647Orientation.signs 0 box36647_15_gram423_right

def box36647_15_gram527_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram423_right 0 0 4 6 (-176538294099918) false).map Grid.toRows)
def box36647_15_gram527_left : Option (Grid 11) := box36647_15_gram527_leftRows.map Grid.ofRows
theorem box36647_15_gram527_left_eq : splitChild? row36647Orientation.signs box36647_15_gram423_right 0 0 4 6 (-176538294099918) false = box36647_15_gram527_left := by decide +kernel

def box36647_15_gram527_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram423_right 0 0 4 6 (-176538294099918) true).map Grid.toRows)
def box36647_15_gram527_right : Option (Grid 11) := box36647_15_gram527_rightRows.map Grid.ofRows
theorem box36647_15_gram527_right_eq : splitChild? row36647Orientation.signs box36647_15_gram423_right 0 0 4 6 (-176538294099918) true = box36647_15_gram527_right := by decide +kernel

def box36647_15_gram528_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram527_left.bind (run row36647Orientation.signs 2 0xa4968694))).map Grid.toRows)
def box36647_15_gram528_run0 : Option (Grid 11) := box36647_15_gram528_run0Rows.map Grid.ofRows
theorem box36647_15_gram528_run0_eq : (box36647_15_gram527_left.bind (run row36647Orientation.signs 2 0xa4968694)) = box36647_15_gram528_run0 := by decide +kernel

theorem box36647_15_gram528_run : box36647_15_gram527_left.bind (run row36647Orientation.signs 2 0xa4968694) = box36647_15_gram528_run0 :=
  box36647_15_gram528_run0_eq

def box36647_15_gram528_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram528_run0 0 0 5 6 (127423732327198) false).map Grid.toRows)
def box36647_15_gram528_left : Option (Grid 11) := box36647_15_gram528_leftRows.map Grid.ofRows
theorem box36647_15_gram528_left_eq : splitChild? row36647Orientation.signs box36647_15_gram528_run0 0 0 5 6 (127423732327198) false = box36647_15_gram528_left := by decide +kernel

def box36647_15_gram528_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram528_run0 0 0 5 6 (127423732327198) true).map Grid.toRows)
def box36647_15_gram528_right : Option (Grid 11) := box36647_15_gram528_rightRows.map Grid.ofRows
theorem box36647_15_gram528_right_eq : splitChild? row36647Orientation.signs box36647_15_gram528_run0 0 0 5 6 (127423732327198) true = box36647_15_gram528_right := by decide +kernel

def box36647_15_gram529_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram528_left.bind (run row36647Orientation.signs 1 0xa265))).map Grid.toRows)
def box36647_15_gram529_run0 : Option (Grid 11) := box36647_15_gram529_run0Rows.map Grid.ofRows
theorem box36647_15_gram529_run0_eq : (box36647_15_gram528_left.bind (run row36647Orientation.signs 1 0xa265)) = box36647_15_gram529_run0 := by decide +kernel

theorem box36647_15_gram529_run : box36647_15_gram528_left.bind (run row36647Orientation.signs 1 0xa265) = box36647_15_gram529_run0 :=
  box36647_15_gram529_run0_eq

def box36647_15_gram529_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram529_run0 0 0 4 5 (41473249224938) false).map Grid.toRows)
def box36647_15_gram529_left : Option (Grid 11) := box36647_15_gram529_leftRows.map Grid.ofRows
theorem box36647_15_gram529_left_eq : splitChild? row36647Orientation.signs box36647_15_gram529_run0 0 0 4 5 (41473249224938) false = box36647_15_gram529_left := by decide +kernel

def box36647_15_gram529_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram529_run0 0 0 4 5 (41473249224938) true).map Grid.toRows)
def box36647_15_gram529_right : Option (Grid 11) := box36647_15_gram529_rightRows.map Grid.ofRows
theorem box36647_15_gram529_right_eq : splitChild? row36647Orientation.signs box36647_15_gram529_run0 0 0 4 5 (41473249224938) true = box36647_15_gram529_right := by decide +kernel

def box36647_15_gram570_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram528_right.bind (run row36647Orientation.signs 1 0xa265))).map Grid.toRows)
def box36647_15_gram570_run0 : Option (Grid 11) := box36647_15_gram570_run0Rows.map Grid.ofRows
theorem box36647_15_gram570_run0_eq : (box36647_15_gram528_right.bind (run row36647Orientation.signs 1 0xa265)) = box36647_15_gram570_run0 := by decide +kernel

theorem box36647_15_gram570_run : box36647_15_gram528_right.bind (run row36647Orientation.signs 1 0xa265) = box36647_15_gram570_run0 :=
  box36647_15_gram570_run0_eq

def box36647_15_gram570_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram570_run0 0 0 4 5 (41473249224938) false).map Grid.toRows)
def box36647_15_gram570_left : Option (Grid 11) := box36647_15_gram570_leftRows.map Grid.ofRows
theorem box36647_15_gram570_left_eq : splitChild? row36647Orientation.signs box36647_15_gram570_run0 0 0 4 5 (41473249224938) false = box36647_15_gram570_left := by decide +kernel

def box36647_15_gram570_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram570_run0 0 0 4 5 (41473249224938) true).map Grid.toRows)
def box36647_15_gram570_right : Option (Grid 11) := box36647_15_gram570_rightRows.map Grid.ofRows
theorem box36647_15_gram570_right_eq : splitChild? row36647Orientation.signs box36647_15_gram570_run0 0 0 4 5 (41473249224938) true = box36647_15_gram570_right := by decide +kernel

def box36647_15_gram630_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram422_right.bind (run row36647Orientation.signs 2 0x92767652))).map Grid.toRows)
def box36647_15_gram630_run0 : Option (Grid 11) := box36647_15_gram630_run0Rows.map Grid.ofRows
theorem box36647_15_gram630_run0_eq : (box36647_15_gram422_right.bind (run row36647Orientation.signs 2 0x92767652)) = box36647_15_gram630_run0 := by decide +kernel

theorem box36647_15_gram630_run : box36647_15_gram422_right.bind (run row36647Orientation.signs 2 0x92767652) = box36647_15_gram630_run0 :=
  box36647_15_gram630_run0_eq

def box36647_15_gram630_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram630_run0 0 0 4 5 (29194608781758) false).map Grid.toRows)
def box36647_15_gram630_left : Option (Grid 11) := box36647_15_gram630_leftRows.map Grid.ofRows
theorem box36647_15_gram630_left_eq : splitChild? row36647Orientation.signs box36647_15_gram630_run0 0 0 4 5 (29194608781758) false = box36647_15_gram630_left := by decide +kernel

def box36647_15_gram630_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram630_run0 0 0 4 5 (29194608781758) true).map Grid.toRows)
def box36647_15_gram630_right : Option (Grid 11) := box36647_15_gram630_rightRows.map Grid.ofRows
theorem box36647_15_gram630_right_eq : splitChild? row36647Orientation.signs box36647_15_gram630_run0 0 0 4 5 (29194608781758) true = box36647_15_gram630_right := by decide +kernel

def box36647_15_gram631_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram630_left.bind (run row36647Orientation.signs 1 0xa451))).map Grid.toRows)
def box36647_15_gram631_run0 : Option (Grid 11) := box36647_15_gram631_run0Rows.map Grid.ofRows
theorem box36647_15_gram631_run0_eq : (box36647_15_gram630_left.bind (run row36647Orientation.signs 1 0xa451)) = box36647_15_gram631_run0 := by decide +kernel

theorem box36647_15_gram631_run : box36647_15_gram630_left.bind (run row36647Orientation.signs 1 0xa451) = box36647_15_gram631_run0 :=
  box36647_15_gram631_run0_eq

def box36647_15_gram631_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram631_run0 0 0 4 6 (-176538294099918) false).map Grid.toRows)
def box36647_15_gram631_left : Option (Grid 11) := box36647_15_gram631_leftRows.map Grid.ofRows
theorem box36647_15_gram631_left_eq : splitChild? row36647Orientation.signs box36647_15_gram631_run0 0 0 4 6 (-176538294099918) false = box36647_15_gram631_left := by decide +kernel

def box36647_15_gram631_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram631_run0 0 0 4 6 (-176538294099918) true).map Grid.toRows)
def box36647_15_gram631_right : Option (Grid 11) := box36647_15_gram631_rightRows.map Grid.ofRows
theorem box36647_15_gram631_right_eq : splitChild? row36647Orientation.signs box36647_15_gram631_run0 0 0 4 6 (-176538294099918) true = box36647_15_gram631_right := by decide +kernel

def box36647_15_gram632_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram631_left.bind (run row36647Orientation.signs 3 0xa49686949864))).map Grid.toRows)
def box36647_15_gram632_run0 : Option (Grid 11) := box36647_15_gram632_run0Rows.map Grid.ofRows
theorem box36647_15_gram632_run0_eq : (box36647_15_gram631_left.bind (run row36647Orientation.signs 3 0xa49686949864)) = box36647_15_gram632_run0 := by decide +kernel

theorem box36647_15_gram632_run : box36647_15_gram631_left.bind (run row36647Orientation.signs 3 0xa49686949864) = box36647_15_gram632_run0 :=
  box36647_15_gram632_run0_eq

def box36647_15_gram632_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram632_run0 0 0 5 6 (175248526897105) false).map Grid.toRows)
def box36647_15_gram632_left : Option (Grid 11) := box36647_15_gram632_leftRows.map Grid.ofRows
theorem box36647_15_gram632_left_eq : splitChild? row36647Orientation.signs box36647_15_gram632_run0 0 0 5 6 (175248526897105) false = box36647_15_gram632_left := by decide +kernel

def box36647_15_gram632_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram632_run0 0 0 5 6 (175248526897105) true).map Grid.toRows)
def box36647_15_gram632_right : Option (Grid 11) := box36647_15_gram632_rightRows.map Grid.ofRows
theorem box36647_15_gram632_right_eq : splitChild? row36647Orientation.signs box36647_15_gram632_run0 0 0 5 6 (175248526897105) true = box36647_15_gram632_right := by decide +kernel

def box36647_15_gram633_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram632_left.bind (run row36647Orientation.signs 2 0x82a6a265))).map Grid.toRows)
def box36647_15_gram633_run0 : Option (Grid 11) := box36647_15_gram633_run0Rows.map Grid.ofRows
theorem box36647_15_gram633_run0_eq : (box36647_15_gram632_left.bind (run row36647Orientation.signs 2 0x82a6a265)) = box36647_15_gram633_run0 := by decide +kernel

theorem box36647_15_gram633_run : box36647_15_gram632_left.bind (run row36647Orientation.signs 2 0x82a6a265) = box36647_15_gram633_run0 :=
  box36647_15_gram633_run0_eq

def box36647_15_gram633_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram633_run0 0 0 4 5 (16915968338578) false).map Grid.toRows)
def box36647_15_gram633_left : Option (Grid 11) := box36647_15_gram633_leftRows.map Grid.ofRows
theorem box36647_15_gram633_left_eq : splitChild? row36647Orientation.signs box36647_15_gram633_run0 0 0 4 5 (16915968338578) false = box36647_15_gram633_left := by decide +kernel

def box36647_15_gram633_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram633_run0 0 0 4 5 (16915968338578) true).map Grid.toRows)
def box36647_15_gram633_right : Option (Grid 11) := box36647_15_gram633_rightRows.map Grid.ofRows
theorem box36647_15_gram633_right_eq : splitChild? row36647Orientation.signs box36647_15_gram633_run0 0 0 4 5 (16915968338578) true = box36647_15_gram633_right := by decide +kernel

def box36647_15_gram685_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram631_right.bind (run row36647Orientation.signs 1 0x4296))).map Grid.toRows)
def box36647_15_gram685_run0 : Option (Grid 11) := box36647_15_gram685_run0Rows.map Grid.ofRows
theorem box36647_15_gram685_run0_eq : (box36647_15_gram631_right.bind (run row36647Orientation.signs 1 0x4296)) = box36647_15_gram685_run0 := by decide +kernel

theorem box36647_15_gram685_run : box36647_15_gram631_right.bind (run row36647Orientation.signs 1 0x4296) = box36647_15_gram685_run0 :=
  box36647_15_gram685_run0_eq

def box36647_15_gram685_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram685_run0 0 0 5 6 (176538294099918) false).map Grid.toRows)
def box36647_15_gram685_left : Option (Grid 11) := box36647_15_gram685_leftRows.map Grid.ofRows
theorem box36647_15_gram685_left_eq : splitChild? row36647Orientation.signs box36647_15_gram685_run0 0 0 5 6 (176538294099918) false = box36647_15_gram685_left := by decide +kernel

def box36647_15_gram685_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram685_run0 0 0 5 6 (176538294099918) true).map Grid.toRows)
def box36647_15_gram685_right : Option (Grid 11) := box36647_15_gram685_rightRows.map Grid.ofRows
theorem box36647_15_gram685_right_eq : splitChild? row36647Orientation.signs box36647_15_gram685_run0 0 0 5 6 (176538294099918) true = box36647_15_gram685_right := by decide +kernel

theorem box36647_15_gram734_run : box36647_15_gram630_right.bind (run row36647Orientation.signs 0 0x0) = box36647_15_gram630_right :=
  run_from_zero row36647Orientation.signs 0 box36647_15_gram630_right

def box36647_15_gram734_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram630_right 0 0 4 6 (-176538294099918) false).map Grid.toRows)
def box36647_15_gram734_left : Option (Grid 11) := box36647_15_gram734_leftRows.map Grid.ofRows
theorem box36647_15_gram734_left_eq : splitChild? row36647Orientation.signs box36647_15_gram630_right 0 0 4 6 (-176538294099918) false = box36647_15_gram734_left := by decide +kernel

def box36647_15_gram734_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram630_right 0 0 4 6 (-176538294099918) true).map Grid.toRows)
def box36647_15_gram734_right : Option (Grid 11) := box36647_15_gram734_rightRows.map Grid.ofRows
theorem box36647_15_gram734_right_eq : splitChild? row36647Orientation.signs box36647_15_gram630_right 0 0 4 6 (-176538294099918) true = box36647_15_gram734_right := by decide +kernel

def box36647_15_gram735_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram734_left.bind (run row36647Orientation.signs 3 0xa49674968694))).map Grid.toRows)
def box36647_15_gram735_run0 : Option (Grid 11) := box36647_15_gram735_run0Rows.map Grid.ofRows
theorem box36647_15_gram735_run0_eq : (box36647_15_gram734_left.bind (run row36647Orientation.signs 3 0xa49674968694)) = box36647_15_gram735_run0 := by decide +kernel

theorem box36647_15_gram735_run : box36647_15_gram734_left.bind (run row36647Orientation.signs 3 0xa49674968694) = box36647_15_gram735_run0 :=
  box36647_15_gram735_run0_eq

def box36647_15_gram735_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram735_run0 0 0 5 6 (171830746401348) false).map Grid.toRows)
def box36647_15_gram735_left : Option (Grid 11) := box36647_15_gram735_leftRows.map Grid.ofRows
theorem box36647_15_gram735_left_eq : splitChild? row36647Orientation.signs box36647_15_gram735_run0 0 0 5 6 (171830746401348) false = box36647_15_gram735_left := by decide +kernel

def box36647_15_gram735_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram735_run0 0 0 5 6 (171830746401348) true).map Grid.toRows)
def box36647_15_gram735_right : Option (Grid 11) := box36647_15_gram735_rightRows.map Grid.ofRows
theorem box36647_15_gram735_right_eq : splitChild? row36647Orientation.signs box36647_15_gram735_run0 0 0 5 6 (171830746401348) true = box36647_15_gram735_right := by decide +kernel

theorem box36647_15_gram773_run : box36647_15_gram421_right.bind (run row36647Orientation.signs 0 0x0) = box36647_15_gram421_right :=
  run_from_zero row36647Orientation.signs 0 box36647_15_gram421_right

def box36647_15_gram773_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram421_right 0 0 5 6 (151981013213558) false).map Grid.toRows)
def box36647_15_gram773_left : Option (Grid 11) := box36647_15_gram773_leftRows.map Grid.ofRows
theorem box36647_15_gram773_left_eq : splitChild? row36647Orientation.signs box36647_15_gram421_right 0 0 5 6 (151981013213558) false = box36647_15_gram773_left := by decide +kernel

def box36647_15_gram773_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram421_right 0 0 5 6 (151981013213558) true).map Grid.toRows)
def box36647_15_gram773_right : Option (Grid 11) := box36647_15_gram773_rightRows.map Grid.ofRows
theorem box36647_15_gram773_right_eq : splitChild? row36647Orientation.signs box36647_15_gram421_right 0 0 5 6 (151981013213558) true = box36647_15_gram773_right := by decide +kernel

theorem box36647_15_gram844_run : box36647_15_gram420_right.bind (run row36647Orientation.signs 0 0x0) = box36647_15_gram420_right :=
  run_from_zero row36647Orientation.signs 0 box36647_15_gram420_right

def box36647_15_gram844_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram420_right 0 0 4 6 (-151981013213558) false).map Grid.toRows)
def box36647_15_gram844_left : Option (Grid 11) := box36647_15_gram844_leftRows.map Grid.ofRows
theorem box36647_15_gram844_left_eq : splitChild? row36647Orientation.signs box36647_15_gram420_right 0 0 4 6 (-151981013213558) false = box36647_15_gram844_left := by decide +kernel

def box36647_15_gram844_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram420_right 0 0 4 6 (-151981013213558) true).map Grid.toRows)
def box36647_15_gram844_right : Option (Grid 11) := box36647_15_gram844_rightRows.map Grid.ofRows
theorem box36647_15_gram844_right_eq : splitChild? row36647Orientation.signs box36647_15_gram420_right 0 0 4 6 (-151981013213558) true = box36647_15_gram844_right := by decide +kernel

def box36647_15_gram845_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram844_left.bind (run row36647Orientation.signs 1 0xa496))).map Grid.toRows)
def box36647_15_gram845_run0 : Option (Grid 11) := box36647_15_gram845_run0Rows.map Grid.ofRows
theorem box36647_15_gram845_run0_eq : (box36647_15_gram844_left.bind (run row36647Orientation.signs 1 0xa496)) = box36647_15_gram845_run0 := by decide +kernel

theorem box36647_15_gram845_run : box36647_15_gram844_left.bind (run row36647Orientation.signs 1 0xa496) = box36647_15_gram845_run0 :=
  box36647_15_gram845_run0_eq

def box36647_15_gram845_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram845_run0 0 0 5 6 (151981013213558) false).map Grid.toRows)
def box36647_15_gram845_left : Option (Grid 11) := box36647_15_gram845_leftRows.map Grid.ofRows
theorem box36647_15_gram845_left_eq : splitChild? row36647Orientation.signs box36647_15_gram845_run0 0 0 5 6 (151981013213558) false = box36647_15_gram845_left := by decide +kernel

def box36647_15_gram845_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram845_run0 0 0 5 6 (151981013213558) true).map Grid.toRows)
def box36647_15_gram845_right : Option (Grid 11) := box36647_15_gram845_rightRows.map Grid.ofRows
theorem box36647_15_gram845_right_eq : splitChild? row36647Orientation.signs box36647_15_gram845_run0 0 0 5 6 (151981013213558) true = box36647_15_gram845_right := by decide +kernel

theorem box36647_15_gram846_run : box36647_15_gram845_left.bind (run row36647Orientation.signs 0 0x0) = box36647_15_gram845_left :=
  run_from_zero row36647Orientation.signs 0 box36647_15_gram845_left

def box36647_15_gram846_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram845_left 0 0 4 5 (78309170554478) false).map Grid.toRows)
def box36647_15_gram846_left : Option (Grid 11) := box36647_15_gram846_leftRows.map Grid.ofRows
theorem box36647_15_gram846_left_eq : splitChild? row36647Orientation.signs box36647_15_gram845_left 0 0 4 5 (78309170554478) false = box36647_15_gram846_left := by decide +kernel

def box36647_15_gram846_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram845_left 0 0 4 5 (78309170554478) true).map Grid.toRows)
def box36647_15_gram846_right : Option (Grid 11) := box36647_15_gram846_rightRows.map Grid.ofRows
theorem box36647_15_gram846_right_eq : splitChild? row36647Orientation.signs box36647_15_gram845_left 0 0 4 5 (78309170554478) true = box36647_15_gram846_right := by decide +kernel

theorem box36647_15_gram847_run : box36647_15_gram846_left.bind (run row36647Orientation.signs 0 0x0) = box36647_15_gram846_left :=
  run_from_zero row36647Orientation.signs 0 box36647_15_gram846_left

def box36647_15_gram847_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram846_left 0 0 4 6 (-176538294099918) false).map Grid.toRows)
def box36647_15_gram847_left : Option (Grid 11) := box36647_15_gram847_leftRows.map Grid.ofRows
theorem box36647_15_gram847_left_eq : splitChild? row36647Orientation.signs box36647_15_gram846_left 0 0 4 6 (-176538294099918) false = box36647_15_gram847_left := by decide +kernel

def box36647_15_gram847_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram846_left 0 0 4 6 (-176538294099918) true).map Grid.toRows)
def box36647_15_gram847_right : Option (Grid 11) := box36647_15_gram847_rightRows.map Grid.ofRows
theorem box36647_15_gram847_right_eq : splitChild? row36647Orientation.signs box36647_15_gram846_left 0 0 4 6 (-176538294099918) true = box36647_15_gram847_right := by decide +kernel

def box36647_15_gram848_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram847_left.bind (run row36647Orientation.signs 2 0xa4968694))).map Grid.toRows)
def box36647_15_gram848_run0 : Option (Grid 11) := box36647_15_gram848_run0Rows.map Grid.ofRows
theorem box36647_15_gram848_run0_eq : (box36647_15_gram847_left.bind (run row36647Orientation.signs 2 0xa4968694)) = box36647_15_gram848_run0 := by decide +kernel

theorem box36647_15_gram848_run : box36647_15_gram847_left.bind (run row36647Orientation.signs 2 0xa4968694) = box36647_15_gram848_run0 :=
  box36647_15_gram848_run0_eq

def box36647_15_gram848_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram848_run0 0 0 5 6 (127423732327198) false).map Grid.toRows)
def box36647_15_gram848_left : Option (Grid 11) := box36647_15_gram848_leftRows.map Grid.ofRows
theorem box36647_15_gram848_left_eq : splitChild? row36647Orientation.signs box36647_15_gram848_run0 0 0 5 6 (127423732327198) false = box36647_15_gram848_left := by decide +kernel

def box36647_15_gram848_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram848_run0 0 0 5 6 (127423732327198) true).map Grid.toRows)
def box36647_15_gram848_right : Option (Grid 11) := box36647_15_gram848_rightRows.map Grid.ofRows
theorem box36647_15_gram848_right_eq : splitChild? row36647Orientation.signs box36647_15_gram848_run0 0 0 5 6 (127423732327198) true = box36647_15_gram848_right := by decide +kernel

def box36647_15_gram849_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram848_left.bind (run row36647Orientation.signs 2 0x82a6a265))).map Grid.toRows)
def box36647_15_gram849_run0 : Option (Grid 11) := box36647_15_gram849_run0Rows.map Grid.ofRows
theorem box36647_15_gram849_run0_eq : (box36647_15_gram848_left.bind (run row36647Orientation.signs 2 0x82a6a265)) = box36647_15_gram849_run0 := by decide +kernel

theorem box36647_15_gram849_run : box36647_15_gram848_left.bind (run row36647Orientation.signs 2 0x82a6a265) = box36647_15_gram849_run0 :=
  box36647_15_gram849_run0_eq

def box36647_15_gram849_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram849_run0 0 0 4 5 (66030530111298) false).map Grid.toRows)
def box36647_15_gram849_left : Option (Grid 11) := box36647_15_gram849_leftRows.map Grid.ofRows
theorem box36647_15_gram849_left_eq : splitChild? row36647Orientation.signs box36647_15_gram849_run0 0 0 4 5 (66030530111298) false = box36647_15_gram849_left := by decide +kernel

def box36647_15_gram849_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram849_run0 0 0 4 5 (66030530111298) true).map Grid.toRows)
def box36647_15_gram849_right : Option (Grid 11) := box36647_15_gram849_rightRows.map Grid.ofRows
theorem box36647_15_gram849_right_eq : splitChild? row36647Orientation.signs box36647_15_gram849_run0 0 0 4 5 (66030530111298) true = box36647_15_gram849_right := by decide +kernel

def box36647_15_gram892_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram848_right.bind (run row36647Orientation.signs 3 0x615221a5a265))).map Grid.toRows)
def box36647_15_gram892_run0 : Option (Grid 11) := box36647_15_gram892_run0Rows.map Grid.ofRows
theorem box36647_15_gram892_run0_eq : (box36647_15_gram848_right.bind (run row36647Orientation.signs 3 0x615221a5a265)) = box36647_15_gram892_run0 := by decide +kernel

theorem box36647_15_gram892_run : box36647_15_gram848_right.bind (run row36647Orientation.signs 3 0x615221a5a265) = box36647_15_gram892_run0 :=
  box36647_15_gram892_run0_eq

def box36647_15_gram892_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram892_run0 0 0 4 5 (66030530111298) false).map Grid.toRows)
def box36647_15_gram892_left : Option (Grid 11) := box36647_15_gram892_leftRows.map Grid.ofRows
theorem box36647_15_gram892_left_eq : splitChild? row36647Orientation.signs box36647_15_gram892_run0 0 0 4 5 (66030530111298) false = box36647_15_gram892_left := by decide +kernel

def box36647_15_gram892_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram892_run0 0 0 4 5 (66030530111298) true).map Grid.toRows)
def box36647_15_gram892_right : Option (Grid 11) := box36647_15_gram892_rightRows.map Grid.ofRows
theorem box36647_15_gram892_right_eq : splitChild? row36647Orientation.signs box36647_15_gram892_run0 0 0 4 5 (66030530111298) true = box36647_15_gram892_right := by decide +kernel

theorem box36647_15_gram932_run : box36647_15_gram846_right.bind (run row36647Orientation.signs 0 0x0) = box36647_15_gram846_right :=
  run_from_zero row36647Orientation.signs 0 box36647_15_gram846_right

def box36647_15_gram932_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram846_right 0 0 4 6 (-176538294099918) false).map Grid.toRows)
def box36647_15_gram932_left : Option (Grid 11) := box36647_15_gram932_leftRows.map Grid.ofRows
theorem box36647_15_gram932_left_eq : splitChild? row36647Orientation.signs box36647_15_gram846_right 0 0 4 6 (-176538294099918) false = box36647_15_gram932_left := by decide +kernel

def box36647_15_gram932_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram846_right 0 0 4 6 (-176538294099918) true).map Grid.toRows)
def box36647_15_gram932_right : Option (Grid 11) := box36647_15_gram932_rightRows.map Grid.ofRows
theorem box36647_15_gram932_right_eq : splitChild? row36647Orientation.signs box36647_15_gram846_right 0 0 4 6 (-176538294099918) true = box36647_15_gram932_right := by decide +kernel

def box36647_15_gram933_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram932_left.bind (run row36647Orientation.signs 1 0xa496))).map Grid.toRows)
def box36647_15_gram933_run0 : Option (Grid 11) := box36647_15_gram933_run0Rows.map Grid.ofRows
theorem box36647_15_gram933_run0_eq : (box36647_15_gram932_left.bind (run row36647Orientation.signs 1 0xa496)) = box36647_15_gram933_run0 := by decide +kernel

theorem box36647_15_gram933_run : box36647_15_gram932_left.bind (run row36647Orientation.signs 1 0xa496) = box36647_15_gram933_run0 :=
  box36647_15_gram933_run0_eq

def box36647_15_gram933_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram933_run0 0 0 5 6 (127423732327198) false).map Grid.toRows)
def box36647_15_gram933_left : Option (Grid 11) := box36647_15_gram933_leftRows.map Grid.ofRows
theorem box36647_15_gram933_left_eq : splitChild? row36647Orientation.signs box36647_15_gram933_run0 0 0 5 6 (127423732327198) false = box36647_15_gram933_left := by decide +kernel

def box36647_15_gram933_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram933_run0 0 0 5 6 (127423732327198) true).map Grid.toRows)
def box36647_15_gram933_right : Option (Grid 11) := box36647_15_gram933_rightRows.map Grid.ofRows
theorem box36647_15_gram933_right_eq : splitChild? row36647Orientation.signs box36647_15_gram933_run0 0 0 5 6 (127423732327198) true = box36647_15_gram933_right := by decide +kernel

def box36647_15_gram934_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram933_left.bind (run row36647Orientation.signs 1 0xa265))).map Grid.toRows)
def box36647_15_gram934_run0 : Option (Grid 11) := box36647_15_gram934_run0Rows.map Grid.ofRows
theorem box36647_15_gram934_run0_eq : (box36647_15_gram933_left.bind (run row36647Orientation.signs 1 0xa265)) = box36647_15_gram934_run0 := by decide +kernel

theorem box36647_15_gram934_run : box36647_15_gram933_left.bind (run row36647Orientation.signs 1 0xa265) = box36647_15_gram934_run0 :=
  box36647_15_gram934_run0_eq

def box36647_15_gram934_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram934_run0 0 0 4 5 (90587810997658) false).map Grid.toRows)
def box36647_15_gram934_left : Option (Grid 11) := box36647_15_gram934_leftRows.map Grid.ofRows
theorem box36647_15_gram934_left_eq : splitChild? row36647Orientation.signs box36647_15_gram934_run0 0 0 4 5 (90587810997658) false = box36647_15_gram934_left := by decide +kernel

def box36647_15_gram934_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram934_run0 0 0 4 5 (90587810997658) true).map Grid.toRows)
def box36647_15_gram934_right : Option (Grid 11) := box36647_15_gram934_rightRows.map Grid.ofRows
theorem box36647_15_gram934_right_eq : splitChild? row36647Orientation.signs box36647_15_gram934_run0 0 0 4 5 (90587810997658) true = box36647_15_gram934_right := by decide +kernel

def box36647_15_gram935_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram934_left.bind (run row36647Orientation.signs 1 0x82a6))).map Grid.toRows)
def box36647_15_gram935_run0 : Option (Grid 11) := box36647_15_gram935_run0Rows.map Grid.ofRows
theorem box36647_15_gram935_run0_eq : (box36647_15_gram934_left.bind (run row36647Orientation.signs 1 0x82a6)) = box36647_15_gram935_run0 := by decide +kernel

theorem box36647_15_gram935_run : box36647_15_gram934_left.bind (run row36647Orientation.signs 1 0x82a6) = box36647_15_gram935_run0 :=
  box36647_15_gram935_run0_eq

def box36647_15_gram935_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram935_run0 0 0 4 6 (-188816934543098) false).map Grid.toRows)
def box36647_15_gram935_left : Option (Grid 11) := box36647_15_gram935_leftRows.map Grid.ofRows
theorem box36647_15_gram935_left_eq : splitChild? row36647Orientation.signs box36647_15_gram935_run0 0 0 4 6 (-188816934543098) false = box36647_15_gram935_left := by decide +kernel

def box36647_15_gram935_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram935_run0 0 0 4 6 (-188816934543098) true).map Grid.toRows)
def box36647_15_gram935_right : Option (Grid 11) := box36647_15_gram935_rightRows.map Grid.ofRows
theorem box36647_15_gram935_right_eq : splitChild? row36647Orientation.signs box36647_15_gram935_run0 0 0 4 6 (-188816934543098) true = box36647_15_gram935_right := by decide +kernel

theorem box36647_15_gram1035_run : box36647_15_gram1_right.bind (run row36647Orientation.signs 0 0x0) = box36647_15_gram1_right :=
  run_from_zero row36647Orientation.signs 0 box36647_15_gram1_right

def box36647_15_gram1035_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram1_right 0 0 5 6 (102866451440838) false).map Grid.toRows)
def box36647_15_gram1035_left : Option (Grid 11) := box36647_15_gram1035_leftRows.map Grid.ofRows
theorem box36647_15_gram1035_left_eq : splitChild? row36647Orientation.signs box36647_15_gram1_right 0 0 5 6 (102866451440838) false = box36647_15_gram1035_left := by decide +kernel

def box36647_15_gram1035_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram1_right 0 0 5 6 (102866451440838) true).map Grid.toRows)
def box36647_15_gram1035_right : Option (Grid 11) := box36647_15_gram1035_rightRows.map Grid.ofRows
theorem box36647_15_gram1035_right_eq : splitChild? row36647Orientation.signs box36647_15_gram1_right 0 0 5 6 (102866451440838) true = box36647_15_gram1035_right := by decide +kernel

def box36647_15_gram1084_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram0_right.bind (run row36647Orientation.signs 1 0xa451))).map Grid.toRows)
def box36647_15_gram1084_run0 : Option (Grid 11) := box36647_15_gram1084_run0Rows.map Grid.ofRows
theorem box36647_15_gram1084_run0_eq : (box36647_15_gram0_right.bind (run row36647Orientation.signs 1 0xa451)) = box36647_15_gram1084_run0 := by decide +kernel

theorem box36647_15_gram1084_run : box36647_15_gram0_right.bind (run row36647Orientation.signs 1 0xa451) = box36647_15_gram1084_run0 :=
  box36647_15_gram1084_run0_eq

def box36647_15_gram1084_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram1084_run0 0 0 4 6 (-102866451440838) false).map Grid.toRows)
def box36647_15_gram1084_left : Option (Grid 11) := box36647_15_gram1084_leftRows.map Grid.ofRows
theorem box36647_15_gram1084_left_eq : splitChild? row36647Orientation.signs box36647_15_gram1084_run0 0 0 4 6 (-102866451440838) false = box36647_15_gram1084_left := by decide +kernel

def box36647_15_gram1084_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram1084_run0 0 0 4 6 (-102866451440838) true).map Grid.toRows)
def box36647_15_gram1084_right : Option (Grid 11) := box36647_15_gram1084_rightRows.map Grid.ofRows
theorem box36647_15_gram1084_right_eq : splitChild? row36647Orientation.signs box36647_15_gram1084_run0 0 0 4 6 (-102866451440838) true = box36647_15_gram1084_right := by decide +kernel

theorem box36647_15_gram1085_run : box36647_15_gram1084_left.bind (run row36647Orientation.signs 0 0x0) = box36647_15_gram1084_left :=
  run_from_zero row36647Orientation.signs 0 box36647_15_gram1084_left

def box36647_15_gram1085_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram1084_left 0 0 5 6 (102866451440838) false).map Grid.toRows)
def box36647_15_gram1085_left : Option (Grid 11) := box36647_15_gram1085_leftRows.map Grid.ofRows
theorem box36647_15_gram1085_left_eq : splitChild? row36647Orientation.signs box36647_15_gram1084_left 0 0 5 6 (102866451440838) false = box36647_15_gram1085_left := by decide +kernel

def box36647_15_gram1085_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram1084_left 0 0 5 6 (102866451440838) true).map Grid.toRows)
def box36647_15_gram1085_right : Option (Grid 11) := box36647_15_gram1085_rightRows.map Grid.ofRows
theorem box36647_15_gram1085_right_eq : splitChild? row36647Orientation.signs box36647_15_gram1084_left 0 0 5 6 (102866451440838) true = box36647_15_gram1085_right := by decide +kernel

def box36647_15_gram1086_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram1085_left.bind (run row36647Orientation.signs 1 0x61a5))).map Grid.toRows)
def box36647_15_gram1086_run0 : Option (Grid 11) := box36647_15_gram1086_run0Rows.map Grid.ofRows
theorem box36647_15_gram1086_run0_eq : (box36647_15_gram1085_left.bind (run row36647Orientation.signs 1 0x61a5)) = box36647_15_gram1086_run0 := by decide +kernel

theorem box36647_15_gram1086_run : box36647_15_gram1085_left.bind (run row36647Orientation.signs 1 0x61a5) = box36647_15_gram1086_run0 :=
  box36647_15_gram1086_run0_eq

def box36647_15_gram1086_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram1086_run0 0 0 4 5 (151981013213558) false).map Grid.toRows)
def box36647_15_gram1086_left : Option (Grid 11) := box36647_15_gram1086_leftRows.map Grid.ofRows
theorem box36647_15_gram1086_left_eq : splitChild? row36647Orientation.signs box36647_15_gram1086_run0 0 0 4 5 (151981013213558) false = box36647_15_gram1086_left := by decide +kernel

def box36647_15_gram1086_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram1086_run0 0 0 4 5 (151981013213558) true).map Grid.toRows)
def box36647_15_gram1086_right : Option (Grid 11) := box36647_15_gram1086_rightRows.map Grid.ofRows
theorem box36647_15_gram1086_right_eq : splitChild? row36647Orientation.signs box36647_15_gram1086_run0 0 0 4 5 (151981013213558) true = box36647_15_gram1086_right := by decide +kernel

theorem box36647_15_gram1087_run : box36647_15_gram1086_left.bind (run row36647Orientation.signs 0 0x0) = box36647_15_gram1086_left :=
  run_from_zero row36647Orientation.signs 0 box36647_15_gram1086_left

def box36647_15_gram1087_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram1086_left 0 0 4 6 (-151981013213558) false).map Grid.toRows)
def box36647_15_gram1087_left : Option (Grid 11) := box36647_15_gram1087_leftRows.map Grid.ofRows
theorem box36647_15_gram1087_left_eq : splitChild? row36647Orientation.signs box36647_15_gram1086_left 0 0 4 6 (-151981013213558) false = box36647_15_gram1087_left := by decide +kernel

def box36647_15_gram1087_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram1086_left 0 0 4 6 (-151981013213558) true).map Grid.toRows)
def box36647_15_gram1087_right : Option (Grid 11) := box36647_15_gram1087_rightRows.map Grid.ofRows
theorem box36647_15_gram1087_right_eq : splitChild? row36647Orientation.signs box36647_15_gram1086_left 0 0 4 6 (-151981013213558) true = box36647_15_gram1087_right := by decide +kernel

def box36647_15_gram1088_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram1087_left.bind (run row36647Orientation.signs 1 0xa496))).map Grid.toRows)
def box36647_15_gram1088_run0 : Option (Grid 11) := box36647_15_gram1088_run0Rows.map Grid.ofRows
theorem box36647_15_gram1088_run0_eq : (box36647_15_gram1087_left.bind (run row36647Orientation.signs 1 0xa496)) = box36647_15_gram1088_run0 := by decide +kernel

theorem box36647_15_gram1088_run : box36647_15_gram1087_left.bind (run row36647Orientation.signs 1 0xa496) = box36647_15_gram1088_run0 :=
  box36647_15_gram1088_run0_eq

def box36647_15_gram1088_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram1088_run0 0 0 5 6 (53751889668118) false).map Grid.toRows)
def box36647_15_gram1088_left : Option (Grid 11) := box36647_15_gram1088_leftRows.map Grid.ofRows
theorem box36647_15_gram1088_left_eq : splitChild? row36647Orientation.signs box36647_15_gram1088_run0 0 0 5 6 (53751889668118) false = box36647_15_gram1088_left := by decide +kernel

def box36647_15_gram1088_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram1088_run0 0 0 5 6 (53751889668118) true).map Grid.toRows)
def box36647_15_gram1088_right : Option (Grid 11) := box36647_15_gram1088_rightRows.map Grid.ofRows
theorem box36647_15_gram1088_right_eq : splitChild? row36647Orientation.signs box36647_15_gram1088_run0 0 0 5 6 (53751889668118) true = box36647_15_gram1088_right := by decide +kernel

theorem box36647_15_gram1110_run : box36647_15_gram1088_right.bind (run row36647Orientation.signs 0 0x0) = box36647_15_gram1088_right :=
  run_from_zero row36647Orientation.signs 0 box36647_15_gram1088_right

def box36647_15_gram1110_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram1088_right 0 0 4 5 (127423732327198) false).map Grid.toRows)
def box36647_15_gram1110_left : Option (Grid 11) := box36647_15_gram1110_leftRows.map Grid.ofRows
theorem box36647_15_gram1110_left_eq : splitChild? row36647Orientation.signs box36647_15_gram1088_right 0 0 4 5 (127423732327198) false = box36647_15_gram1110_left := by decide +kernel

def box36647_15_gram1110_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram1088_right 0 0 4 5 (127423732327198) true).map Grid.toRows)
def box36647_15_gram1110_right : Option (Grid 11) := box36647_15_gram1110_rightRows.map Grid.ofRows
theorem box36647_15_gram1110_right_eq : splitChild? row36647Orientation.signs box36647_15_gram1088_right 0 0 4 5 (127423732327198) true = box36647_15_gram1110_right := by decide +kernel

theorem box36647_15_gram1111_run : box36647_15_gram1110_left.bind (run row36647Orientation.signs 0 0x0) = box36647_15_gram1110_left :=
  run_from_zero row36647Orientation.signs 0 box36647_15_gram1110_left

def box36647_15_gram1111_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram1110_left 0 0 4 6 (-176538294099918) false).map Grid.toRows)
def box36647_15_gram1111_left : Option (Grid 11) := box36647_15_gram1111_leftRows.map Grid.ofRows
theorem box36647_15_gram1111_left_eq : splitChild? row36647Orientation.signs box36647_15_gram1110_left 0 0 4 6 (-176538294099918) false = box36647_15_gram1111_left := by decide +kernel

def box36647_15_gram1111_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram1110_left 0 0 4 6 (-176538294099918) true).map Grid.toRows)
def box36647_15_gram1111_right : Option (Grid 11) := box36647_15_gram1111_rightRows.map Grid.ofRows
theorem box36647_15_gram1111_right_eq : splitChild? row36647Orientation.signs box36647_15_gram1110_left 0 0 4 6 (-176538294099918) true = box36647_15_gram1111_right := by decide +kernel

def box36647_15_gram1112_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram1111_left.bind (run row36647Orientation.signs 2 0xa4968694))).map Grid.toRows)
def box36647_15_gram1112_run0 : Option (Grid 11) := box36647_15_gram1112_run0Rows.map Grid.ofRows
theorem box36647_15_gram1112_run0_eq : (box36647_15_gram1111_left.bind (run row36647Orientation.signs 2 0xa4968694)) = box36647_15_gram1112_run0 := by decide +kernel

theorem box36647_15_gram1112_run : box36647_15_gram1111_left.bind (run row36647Orientation.signs 2 0xa4968694) = box36647_15_gram1112_run0 :=
  box36647_15_gram1112_run0_eq

def box36647_15_gram1112_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram1112_run0 0 0 5 6 (78309170554478) false).map Grid.toRows)
def box36647_15_gram1112_left : Option (Grid 11) := box36647_15_gram1112_leftRows.map Grid.ofRows
theorem box36647_15_gram1112_left_eq : splitChild? row36647Orientation.signs box36647_15_gram1112_run0 0 0 5 6 (78309170554478) false = box36647_15_gram1112_left := by decide +kernel

def box36647_15_gram1112_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram1112_run0 0 0 5 6 (78309170554478) true).map Grid.toRows)
def box36647_15_gram1112_right : Option (Grid 11) := box36647_15_gram1112_rightRows.map Grid.ofRows
theorem box36647_15_gram1112_right_eq : splitChild? row36647Orientation.signs box36647_15_gram1112_run0 0 0 5 6 (78309170554478) true = box36647_15_gram1112_right := by decide +kernel

def box36647_15_gram1113_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram1112_left.bind (run row36647Orientation.signs 2 0x82a6a265))).map Grid.toRows)
def box36647_15_gram1113_run0 : Option (Grid 11) := box36647_15_gram1113_run0Rows.map Grid.ofRows
theorem box36647_15_gram1113_run0_eq : (box36647_15_gram1112_left.bind (run row36647Orientation.signs 2 0x82a6a265)) = box36647_15_gram1113_run0 := by decide +kernel

theorem box36647_15_gram1113_run : box36647_15_gram1112_left.bind (run row36647Orientation.signs 2 0x82a6a265) = box36647_15_gram1113_run0 :=
  box36647_15_gram1113_run0_eq

def box36647_15_gram1113_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram1113_run0 0 0 4 5 (115145091884018) false).map Grid.toRows)
def box36647_15_gram1113_left : Option (Grid 11) := box36647_15_gram1113_leftRows.map Grid.ofRows
theorem box36647_15_gram1113_left_eq : splitChild? row36647Orientation.signs box36647_15_gram1113_run0 0 0 4 5 (115145091884018) false = box36647_15_gram1113_left := by decide +kernel

def box36647_15_gram1113_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram1113_run0 0 0 4 5 (115145091884018) true).map Grid.toRows)
def box36647_15_gram1113_right : Option (Grid 11) := box36647_15_gram1113_rightRows.map Grid.ofRows
theorem box36647_15_gram1113_right_eq : splitChild? row36647Orientation.signs box36647_15_gram1113_run0 0 0 4 5 (115145091884018) true = box36647_15_gram1113_right := by decide +kernel

def box36647_15_gram1156_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram1112_right.bind (run row36647Orientation.signs 2 0x42a6a265))).map Grid.toRows)
def box36647_15_gram1156_run0 : Option (Grid 11) := box36647_15_gram1156_run0Rows.map Grid.ofRows
theorem box36647_15_gram1156_run0_eq : (box36647_15_gram1112_right.bind (run row36647Orientation.signs 2 0x42a6a265)) = box36647_15_gram1156_run0 := by decide +kernel

theorem box36647_15_gram1156_run : box36647_15_gram1112_right.bind (run row36647Orientation.signs 2 0x42a6a265) = box36647_15_gram1156_run0 :=
  box36647_15_gram1156_run0_eq

def box36647_15_gram1156_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram1156_run0 0 0 4 5 (115145091884018) false).map Grid.toRows)
def box36647_15_gram1156_left : Option (Grid 11) := box36647_15_gram1156_leftRows.map Grid.ofRows
theorem box36647_15_gram1156_left_eq : splitChild? row36647Orientation.signs box36647_15_gram1156_run0 0 0 4 5 (115145091884018) false = box36647_15_gram1156_left := by decide +kernel

def box36647_15_gram1156_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram1156_run0 0 0 4 5 (115145091884018) true).map Grid.toRows)
def box36647_15_gram1156_right : Option (Grid 11) := box36647_15_gram1156_rightRows.map Grid.ofRows
theorem box36647_15_gram1156_right_eq : splitChild? row36647Orientation.signs box36647_15_gram1156_run0 0 0 4 5 (115145091884018) true = box36647_15_gram1156_right := by decide +kernel

def box36647_15_gram1192_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram1110_right.bind (run row36647Orientation.signs 2 0x8654a451))).map Grid.toRows)
def box36647_15_gram1192_run0 : Option (Grid 11) := box36647_15_gram1192_run0Rows.map Grid.ofRows
theorem box36647_15_gram1192_run0_eq : (box36647_15_gram1110_right.bind (run row36647Orientation.signs 2 0x8654a451)) = box36647_15_gram1192_run0 := by decide +kernel

theorem box36647_15_gram1192_run : box36647_15_gram1110_right.bind (run row36647Orientation.signs 2 0x8654a451) = box36647_15_gram1192_run0 :=
  box36647_15_gram1192_run0_eq

def box36647_15_gram1192_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram1192_run0 0 0 4 6 (-176538294099918) false).map Grid.toRows)
def box36647_15_gram1192_left : Option (Grid 11) := box36647_15_gram1192_leftRows.map Grid.ofRows
theorem box36647_15_gram1192_left_eq : splitChild? row36647Orientation.signs box36647_15_gram1192_run0 0 0 4 6 (-176538294099918) false = box36647_15_gram1192_left := by decide +kernel

def box36647_15_gram1192_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram1192_run0 0 0 4 6 (-176538294099918) true).map Grid.toRows)
def box36647_15_gram1192_right : Option (Grid 11) := box36647_15_gram1192_rightRows.map Grid.ofRows
theorem box36647_15_gram1192_right_eq : splitChild? row36647Orientation.signs box36647_15_gram1192_run0 0 0 4 6 (-176538294099918) true = box36647_15_gram1192_right := by decide +kernel

def box36647_15_gram1193_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram1192_left.bind (run row36647Orientation.signs 4 0xa964a49698648654))).map Grid.toRows)
def box36647_15_gram1193_run0 : Option (Grid 11) := box36647_15_gram1193_run0Rows.map Grid.ofRows
theorem box36647_15_gram1193_run0_eq : (box36647_15_gram1192_left.bind (run row36647Orientation.signs 4 0xa964a49698648654)) = box36647_15_gram1193_run0 := by decide +kernel

theorem box36647_15_gram1193_run : box36647_15_gram1192_left.bind (run row36647Orientation.signs 4 0xa964a49698648654) = box36647_15_gram1193_run0 :=
  box36647_15_gram1193_run0_eq

def box36647_15_gram1193_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram1193_run0 0 0 5 6 (78309170554478) false).map Grid.toRows)
def box36647_15_gram1193_left : Option (Grid 11) := box36647_15_gram1193_leftRows.map Grid.ofRows
theorem box36647_15_gram1193_left_eq : splitChild? row36647Orientation.signs box36647_15_gram1193_run0 0 0 5 6 (78309170554478) false = box36647_15_gram1193_left := by decide +kernel

def box36647_15_gram1193_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram1193_run0 0 0 5 6 (78309170554478) true).map Grid.toRows)
def box36647_15_gram1193_right : Option (Grid 11) := box36647_15_gram1193_rightRows.map Grid.ofRows
theorem box36647_15_gram1193_right_eq : splitChild? row36647Orientation.signs box36647_15_gram1193_run0 0 0 5 6 (78309170554478) true = box36647_15_gram1193_right := by decide +kernel

def box36647_15_gram1256_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram1086_right.bind (run row36647Orientation.signs 2 0xa4514051))).map Grid.toRows)
def box36647_15_gram1256_run0 : Option (Grid 11) := box36647_15_gram1256_run0Rows.map Grid.ofRows
theorem box36647_15_gram1256_run0_eq : (box36647_15_gram1086_right.bind (run row36647Orientation.signs 2 0xa4514051)) = box36647_15_gram1256_run0 := by decide +kernel

theorem box36647_15_gram1256_run : box36647_15_gram1086_right.bind (run row36647Orientation.signs 2 0xa4514051) = box36647_15_gram1256_run0 :=
  box36647_15_gram1256_run0_eq

def box36647_15_gram1256_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram1256_run0 0 0 4 6 (-151981013213558) false).map Grid.toRows)
def box36647_15_gram1256_left : Option (Grid 11) := box36647_15_gram1256_leftRows.map Grid.ofRows
theorem box36647_15_gram1256_left_eq : splitChild? row36647Orientation.signs box36647_15_gram1256_run0 0 0 4 6 (-151981013213558) false = box36647_15_gram1256_left := by decide +kernel

def box36647_15_gram1256_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram1256_run0 0 0 4 6 (-151981013213558) true).map Grid.toRows)
def box36647_15_gram1256_right : Option (Grid 11) := box36647_15_gram1256_rightRows.map Grid.ofRows
theorem box36647_15_gram1256_right_eq : splitChild? row36647Orientation.signs box36647_15_gram1256_run0 0 0 4 6 (-151981013213558) true = box36647_15_gram1256_right := by decide +kernel

def box36647_15_gram1257_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram1256_left.bind (run row36647Orientation.signs 3 0x9864a49686a4))).map Grid.toRows)
def box36647_15_gram1257_run0 : Option (Grid 11) := box36647_15_gram1257_run0Rows.map Grid.ofRows
theorem box36647_15_gram1257_run0_eq : (box36647_15_gram1256_left.bind (run row36647Orientation.signs 3 0x9864a49686a4)) = box36647_15_gram1257_run0 := by decide +kernel

theorem box36647_15_gram1257_run : box36647_15_gram1256_left.bind (run row36647Orientation.signs 3 0x9864a49686a4) = box36647_15_gram1257_run0 :=
  box36647_15_gram1257_run0_eq

def box36647_15_gram1257_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram1257_run0 0 0 5 6 (53751889668118) false).map Grid.toRows)
def box36647_15_gram1257_left : Option (Grid 11) := box36647_15_gram1257_leftRows.map Grid.ofRows
theorem box36647_15_gram1257_left_eq : splitChild? row36647Orientation.signs box36647_15_gram1257_run0 0 0 5 6 (53751889668118) false = box36647_15_gram1257_left := by decide +kernel

def box36647_15_gram1257_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram1257_run0 0 0 5 6 (53751889668118) true).map Grid.toRows)
def box36647_15_gram1257_right : Option (Grid 11) := box36647_15_gram1257_rightRows.map Grid.ofRows
theorem box36647_15_gram1257_right_eq : splitChild? row36647Orientation.signs box36647_15_gram1257_run0 0 0 5 6 (53751889668118) true = box36647_15_gram1257_right := by decide +kernel

def box36647_15_gram1263_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram1257_right.bind (run row36647Orientation.signs 1 0xa265))).map Grid.toRows)
def box36647_15_gram1263_run0 : Option (Grid 11) := box36647_15_gram1263_run0Rows.map Grid.ofRows
theorem box36647_15_gram1263_run0_eq : (box36647_15_gram1257_right.bind (run row36647Orientation.signs 1 0xa265)) = box36647_15_gram1263_run0 := by decide +kernel

theorem box36647_15_gram1263_run : box36647_15_gram1257_right.bind (run row36647Orientation.signs 1 0xa265) = box36647_15_gram1263_run0 :=
  box36647_15_gram1263_run0_eq

def box36647_15_gram1263_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram1263_run0 0 0 4 5 (176538294099918) false).map Grid.toRows)
def box36647_15_gram1263_left : Option (Grid 11) := box36647_15_gram1263_leftRows.map Grid.ofRows
theorem box36647_15_gram1263_left_eq : splitChild? row36647Orientation.signs box36647_15_gram1263_run0 0 0 4 5 (176538294099918) false = box36647_15_gram1263_left := by decide +kernel

def box36647_15_gram1263_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram1263_run0 0 0 4 5 (176538294099918) true).map Grid.toRows)
def box36647_15_gram1263_right : Option (Grid 11) := box36647_15_gram1263_rightRows.map Grid.ofRows
theorem box36647_15_gram1263_right_eq : splitChild? row36647Orientation.signs box36647_15_gram1263_run0 0 0 4 5 (176538294099918) true = box36647_15_gram1263_right := by decide +kernel

def box36647_15_gram1293_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram1085_right.bind (run row36647Orientation.signs 2 0x92767652))).map Grid.toRows)
def box36647_15_gram1293_run0 : Option (Grid 11) := box36647_15_gram1293_run0Rows.map Grid.ofRows
theorem box36647_15_gram1293_run0_eq : (box36647_15_gram1085_right.bind (run row36647Orientation.signs 2 0x92767652)) = box36647_15_gram1293_run0 := by decide +kernel

theorem box36647_15_gram1293_run : box36647_15_gram1085_right.bind (run row36647Orientation.signs 2 0x92767652) = box36647_15_gram1293_run0 :=
  box36647_15_gram1293_run0_eq

def box36647_15_gram1293_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram1293_run0 0 0 4 5 (151981013213558) false).map Grid.toRows)
def box36647_15_gram1293_left : Option (Grid 11) := box36647_15_gram1293_leftRows.map Grid.ofRows
theorem box36647_15_gram1293_left_eq : splitChild? row36647Orientation.signs box36647_15_gram1293_run0 0 0 4 5 (151981013213558) false = box36647_15_gram1293_left := by decide +kernel

def box36647_15_gram1293_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram1293_run0 0 0 4 5 (151981013213558) true).map Grid.toRows)
def box36647_15_gram1293_right : Option (Grid 11) := box36647_15_gram1293_rightRows.map Grid.ofRows
theorem box36647_15_gram1293_right_eq : splitChild? row36647Orientation.signs box36647_15_gram1293_run0 0 0 4 5 (151981013213558) true = box36647_15_gram1293_right := by decide +kernel

theorem box36647_15_gram1294_run : box36647_15_gram1293_left.bind (run row36647Orientation.signs 0 0x0) = box36647_15_gram1293_left :=
  run_from_zero row36647Orientation.signs 0 box36647_15_gram1293_left

def box36647_15_gram1294_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram1293_left 0 0 4 6 (-151981013213558) false).map Grid.toRows)
def box36647_15_gram1294_left : Option (Grid 11) := box36647_15_gram1294_leftRows.map Grid.ofRows
theorem box36647_15_gram1294_left_eq : splitChild? row36647Orientation.signs box36647_15_gram1293_left 0 0 4 6 (-151981013213558) false = box36647_15_gram1294_left := by decide +kernel

def box36647_15_gram1294_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram1293_left 0 0 4 6 (-151981013213558) true).map Grid.toRows)
def box36647_15_gram1294_right : Option (Grid 11) := box36647_15_gram1294_rightRows.map Grid.ofRows
theorem box36647_15_gram1294_right_eq : splitChild? row36647Orientation.signs box36647_15_gram1293_left 0 0 4 6 (-151981013213558) true = box36647_15_gram1294_right := by decide +kernel

def box36647_15_gram1295_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram1294_left.bind (run row36647Orientation.signs 1 0xa496))).map Grid.toRows)
def box36647_15_gram1295_run0 : Option (Grid 11) := box36647_15_gram1295_run0Rows.map Grid.ofRows
theorem box36647_15_gram1295_run0_eq : (box36647_15_gram1294_left.bind (run row36647Orientation.signs 1 0xa496)) = box36647_15_gram1295_run0 := by decide +kernel

theorem box36647_15_gram1295_run : box36647_15_gram1294_left.bind (run row36647Orientation.signs 1 0xa496) = box36647_15_gram1295_run0 :=
  box36647_15_gram1295_run0_eq

def box36647_15_gram1295_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram1295_run0 0 0 5 6 (150749663268911) false).map Grid.toRows)
def box36647_15_gram1295_left : Option (Grid 11) := box36647_15_gram1295_leftRows.map Grid.ofRows
theorem box36647_15_gram1295_left_eq : splitChild? row36647Orientation.signs box36647_15_gram1295_run0 0 0 5 6 (150749663268911) false = box36647_15_gram1295_left := by decide +kernel

def box36647_15_gram1295_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram1295_run0 0 0 5 6 (150749663268911) true).map Grid.toRows)
def box36647_15_gram1295_right : Option (Grid 11) := box36647_15_gram1295_rightRows.map Grid.ofRows
theorem box36647_15_gram1295_right_eq : splitChild? row36647Orientation.signs box36647_15_gram1295_run0 0 0 5 6 (150749663268911) true = box36647_15_gram1295_right := by decide +kernel

def box36647_15_gram1296_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram1295_left.bind (run row36647Orientation.signs 1 0xa265))).map Grid.toRows)
def box36647_15_gram1296_run0 : Option (Grid 11) := box36647_15_gram1296_run0Rows.map Grid.ofRows
theorem box36647_15_gram1296_run0_eq : (box36647_15_gram1295_left.bind (run row36647Orientation.signs 1 0xa265)) = box36647_15_gram1296_run0 := by decide +kernel

theorem box36647_15_gram1296_run : box36647_15_gram1295_left.bind (run row36647Orientation.signs 1 0xa265) = box36647_15_gram1296_run0 :=
  box36647_15_gram1296_run0_eq

def box36647_15_gram1296_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram1296_run0 0 0 4 5 (127423732327198) false).map Grid.toRows)
def box36647_15_gram1296_left : Option (Grid 11) := box36647_15_gram1296_leftRows.map Grid.ofRows
theorem box36647_15_gram1296_left_eq : splitChild? row36647Orientation.signs box36647_15_gram1296_run0 0 0 4 5 (127423732327198) false = box36647_15_gram1296_left := by decide +kernel

def box36647_15_gram1296_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram1296_run0 0 0 4 5 (127423732327198) true).map Grid.toRows)
def box36647_15_gram1296_right : Option (Grid 11) := box36647_15_gram1296_rightRows.map Grid.ofRows
theorem box36647_15_gram1296_right_eq : splitChild? row36647Orientation.signs box36647_15_gram1296_run0 0 0 4 5 (127423732327198) true = box36647_15_gram1296_right := by decide +kernel

def box36647_15_gram1297_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram1296_left.bind (run row36647Orientation.signs 1 0x8654))).map Grid.toRows)
def box36647_15_gram1297_run0 : Option (Grid 11) := box36647_15_gram1297_run0Rows.map Grid.ofRows
theorem box36647_15_gram1297_run0_eq : (box36647_15_gram1296_left.bind (run row36647Orientation.signs 1 0x8654)) = box36647_15_gram1297_run0 := by decide +kernel

theorem box36647_15_gram1297_run : box36647_15_gram1296_left.bind (run row36647Orientation.signs 1 0x8654) = box36647_15_gram1297_run0 :=
  box36647_15_gram1297_run0_eq

def box36647_15_gram1297_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram1297_run0 0 0 4 6 (-176538294099918) false).map Grid.toRows)
def box36647_15_gram1297_left : Option (Grid 11) := box36647_15_gram1297_leftRows.map Grid.ofRows
theorem box36647_15_gram1297_left_eq : splitChild? row36647Orientation.signs box36647_15_gram1297_run0 0 0 4 6 (-176538294099918) false = box36647_15_gram1297_left := by decide +kernel

def box36647_15_gram1297_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram1297_run0 0 0 4 6 (-176538294099918) true).map Grid.toRows)
def box36647_15_gram1297_right : Option (Grid 11) := box36647_15_gram1297_rightRows.map Grid.ofRows
theorem box36647_15_gram1297_right_eq : splitChild? row36647Orientation.signs box36647_15_gram1297_run0 0 0 4 6 (-176538294099918) true = box36647_15_gram1297_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order11StressFaces
