module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 12112 on coherence interval 7

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box12112_7_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row12112Pattern row12112Cuts (205080908812778, 205265626766245)))).map Grid.toRows)
def box12112_7_start : Option (Grid 12) := box12112_7_startRows.map Grid.ofRows
theorem box12112_7_start_eq : (some (angleStart row12112Pattern row12112Cuts (205080908812778, 205265626766245))) = box12112_7_start := by decide +kernel

def box12112_7_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_7_start.bind (run row12112Orientation.signs 3 0xb38740316320))).map Grid.toRows)
def box12112_7_gram0_run0 : Option (Grid 12) := box12112_7_gram0_run0Rows.map Grid.ofRows
theorem box12112_7_gram0_run0_eq : (box12112_7_start.bind (run row12112Orientation.signs 3 0xb38740316320)) = box12112_7_gram0_run0 := by decide +kernel

theorem box12112_7_gram0_run : box12112_7_start.bind (run row12112Orientation.signs 3 0xb38740316320) = box12112_7_gram0_run0 :=
  box12112_7_gram0_run0_eq

def box12112_7_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_7_gram0_run0 0 0 3 6 (12259436235898) false).map Grid.toRows)
def box12112_7_gram0_left : Option (Grid 12) := box12112_7_gram0_leftRows.map Grid.ofRows
theorem box12112_7_gram0_left_eq : splitChild? row12112Orientation.signs box12112_7_gram0_run0 0 0 3 6 (12259436235898) false = box12112_7_gram0_left := by decide +kernel

def box12112_7_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_7_gram0_run0 0 0 3 6 (12259436235898) true).map Grid.toRows)
def box12112_7_gram0_right : Option (Grid 12) := box12112_7_gram0_rightRows.map Grid.ofRows
theorem box12112_7_gram0_right_eq : splitChild? row12112Orientation.signs box12112_7_gram0_run0 0 0 3 6 (12259436235898) true = box12112_7_gram0_right := by decide +kernel

theorem box12112_7_gram1_run : box12112_7_gram0_left.bind (run row12112Orientation.signs 0 0x0) = box12112_7_gram0_left :=
  run_from_zero row12112Orientation.signs 0 box12112_7_gram0_left

def box12112_7_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_7_gram0_left 0 0 3 6 (-84243659029276) false).map Grid.toRows)
def box12112_7_gram1_left : Option (Grid 12) := box12112_7_gram1_leftRows.map Grid.ofRows
theorem box12112_7_gram1_left_eq : splitChild? row12112Orientation.signs box12112_7_gram0_left 0 0 3 6 (-84243659029276) false = box12112_7_gram1_left := by decide +kernel

def box12112_7_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_7_gram0_left 0 0 3 6 (-84243659029276) true).map Grid.toRows)
def box12112_7_gram1_right : Option (Grid 12) := box12112_7_gram1_rightRows.map Grid.ofRows
theorem box12112_7_gram1_right_eq : splitChild? row12112Orientation.signs box12112_7_gram0_left 0 0 3 6 (-84243659029276) true = box12112_7_gram1_right := by decide +kernel

theorem box12112_7_gram55_run : box12112_7_gram1_right.bind (run row12112Orientation.signs 0 0x0) = box12112_7_gram1_right :=
  run_from_zero row12112Orientation.signs 0 box12112_7_gram1_right

def box12112_7_gram55_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_7_gram1_right 0 0 2 8 (-111315993433103) false).map Grid.toRows)
def box12112_7_gram55_left : Option (Grid 12) := box12112_7_gram55_leftRows.map Grid.ofRows
theorem box12112_7_gram55_left_eq : splitChild? row12112Orientation.signs box12112_7_gram1_right 0 0 2 8 (-111315993433103) false = box12112_7_gram55_left := by decide +kernel

def box12112_7_gram55_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_7_gram1_right 0 0 2 8 (-111315993433103) true).map Grid.toRows)
def box12112_7_gram55_right : Option (Grid 12) := box12112_7_gram55_rightRows.map Grid.ofRows
theorem box12112_7_gram55_right_eq : splitChild? row12112Orientation.signs box12112_7_gram1_right 0 0 2 8 (-111315993433103) true = box12112_7_gram55_right := by decide +kernel

def box12112_7_gram56_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_7_gram55_left.bind (run row12112Orientation.signs 1 0x3280))).map Grid.toRows)
def box12112_7_gram56_run0 : Option (Grid 12) := box12112_7_gram56_run0Rows.map Grid.ofRows
theorem box12112_7_gram56_run0_eq : (box12112_7_gram55_left.bind (run row12112Orientation.signs 1 0x3280)) = box12112_7_gram56_run0 := by decide +kernel

theorem box12112_7_gram56_run : box12112_7_gram55_left.bind (run row12112Orientation.signs 1 0x3280) = box12112_7_gram56_run0 :=
  box12112_7_gram56_run0_eq

def box12112_7_gram56_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_7_gram56_run0 0 0 2 3 (77521922364859) false).map Grid.toRows)
def box12112_7_gram56_left : Option (Grid 12) := box12112_7_gram56_leftRows.map Grid.ofRows
theorem box12112_7_gram56_left_eq : splitChild? row12112Orientation.signs box12112_7_gram56_run0 0 0 2 3 (77521922364859) false = box12112_7_gram56_left := by decide +kernel

def box12112_7_gram56_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_7_gram56_run0 0 0 2 3 (77521922364859) true).map Grid.toRows)
def box12112_7_gram56_right : Option (Grid 12) := box12112_7_gram56_rightRows.map Grid.ofRows
theorem box12112_7_gram56_right_eq : splitChild? row12112Orientation.signs box12112_7_gram56_run0 0 0 2 3 (77521922364859) true = box12112_7_gram56_right := by decide +kernel

def box12112_7_gram57_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_7_gram56_left.bind (run row12112Orientation.signs 1 0x6032))).map Grid.toRows)
def box12112_7_gram57_run0 : Option (Grid 12) := box12112_7_gram57_run0Rows.map Grid.ofRows
theorem box12112_7_gram57_run0_eq : (box12112_7_gram56_left.bind (run row12112Orientation.signs 1 0x6032)) = box12112_7_gram57_run0 := by decide +kernel

theorem box12112_7_gram57_run : box12112_7_gram56_left.bind (run row12112Orientation.signs 1 0x6032) = box12112_7_gram57_run0 :=
  box12112_7_gram57_run0_eq

def box12112_7_gram57_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_7_gram57_run0 0 0 3 6 (-35992111396689) false).map Grid.toRows)
def box12112_7_gram57_left : Option (Grid 12) := box12112_7_gram57_leftRows.map Grid.ofRows
theorem box12112_7_gram57_left_eq : splitChild? row12112Orientation.signs box12112_7_gram57_run0 0 0 3 6 (-35992111396689) false = box12112_7_gram57_left := by decide +kernel

def box12112_7_gram57_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_7_gram57_run0 0 0 3 6 (-35992111396689) true).map Grid.toRows)
def box12112_7_gram57_right : Option (Grid 12) := box12112_7_gram57_rightRows.map Grid.ofRows
theorem box12112_7_gram57_right_eq : splitChild? row12112Orientation.signs box12112_7_gram57_run0 0 0 3 6 (-35992111396689) true = box12112_7_gram57_right := by decide +kernel

def box12112_7_gram109_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_7_gram57_right.bind (run row12112Orientation.signs 1 0x6130))).map Grid.toRows)
def box12112_7_gram109_run0 : Option (Grid 12) := box12112_7_gram109_run0Rows.map Grid.ofRows
theorem box12112_7_gram109_run0_eq : (box12112_7_gram57_right.bind (run row12112Orientation.signs 1 0x6130)) = box12112_7_gram109_run0 := by decide +kernel

theorem box12112_7_gram109_run : box12112_7_gram57_right.bind (run row12112Orientation.signs 1 0x6130) = box12112_7_gram109_run0 :=
  box12112_7_gram109_run0_eq

def box12112_7_gram109_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_7_gram109_run0 0 0 2 8 (-158290810099674) false).map Grid.toRows)
def box12112_7_gram109_left : Option (Grid 12) := box12112_7_gram109_leftRows.map Grid.ofRows
theorem box12112_7_gram109_left_eq : splitChild? row12112Orientation.signs box12112_7_gram109_run0 0 0 2 8 (-158290810099674) false = box12112_7_gram109_left := by decide +kernel

def box12112_7_gram109_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_7_gram109_run0 0 0 2 8 (-158290810099674) true).map Grid.toRows)
def box12112_7_gram109_right : Option (Grid 12) := box12112_7_gram109_rightRows.map Grid.ofRows
theorem box12112_7_gram109_right_eq : splitChild? row12112Orientation.signs box12112_7_gram109_run0 0 0 2 8 (-158290810099674) true = box12112_7_gram109_right := by decide +kernel

theorem box12112_7_gram143_run : box12112_7_gram109_right.bind (run row12112Orientation.signs 0 0x0) = box12112_7_gram109_right :=
  run_from_zero row12112Orientation.signs 0 box12112_7_gram109_right

def box12112_7_gram143_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_7_gram109_right 0 0 2 3 (47444141232409) false).map Grid.toRows)
def box12112_7_gram143_left : Option (Grid 12) := box12112_7_gram143_leftRows.map Grid.ofRows
theorem box12112_7_gram143_left_eq : splitChild? row12112Orientation.signs box12112_7_gram109_right 0 0 2 3 (47444141232409) false = box12112_7_gram143_left := by decide +kernel

def box12112_7_gram143_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_7_gram109_right 0 0 2 3 (47444141232409) true).map Grid.toRows)
def box12112_7_gram143_right : Option (Grid 12) := box12112_7_gram143_rightRows.map Grid.ofRows
theorem box12112_7_gram143_right_eq : splitChild? row12112Orientation.signs box12112_7_gram109_right 0 0 2 3 (47444141232409) true = box12112_7_gram143_right := by decide +kernel

theorem box12112_7_gram195_run : box12112_7_gram55_right.bind (run row12112Orientation.signs 0 0x0) = box12112_7_gram55_right :=
  run_from_zero row12112Orientation.signs 0 box12112_7_gram55_right

def box12112_7_gram195_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_7_gram55_right 0 0 2 3 (83460772100742) false).map Grid.toRows)
def box12112_7_gram195_left : Option (Grid 12) := box12112_7_gram195_leftRows.map Grid.ofRows
theorem box12112_7_gram195_left_eq : splitChild? row12112Orientation.signs box12112_7_gram55_right 0 0 2 3 (83460772100742) false = box12112_7_gram195_left := by decide +kernel

def box12112_7_gram195_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_7_gram55_right 0 0 2 3 (83460772100742) true).map Grid.toRows)
def box12112_7_gram195_right : Option (Grid 12) := box12112_7_gram195_rightRows.map Grid.ofRows
theorem box12112_7_gram195_right_eq : splitChild? row12112Orientation.signs box12112_7_gram55_right 0 0 2 3 (83460772100742) true = box12112_7_gram195_right := by decide +kernel

def box12112_7_gram196_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_7_gram195_left.bind (run row12112Orientation.signs 1 0x6032))).map Grid.toRows)
def box12112_7_gram196_run0 : Option (Grid 12) := box12112_7_gram196_run0Rows.map Grid.ofRows
theorem box12112_7_gram196_run0_eq : (box12112_7_gram195_left.bind (run row12112Orientation.signs 1 0x6032)) = box12112_7_gram196_run0 := by decide +kernel

theorem box12112_7_gram196_run : box12112_7_gram195_left.bind (run row12112Orientation.signs 1 0x6032) = box12112_7_gram196_run0 :=
  box12112_7_gram196_run0_eq

def box12112_7_gram196_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_7_gram196_run0 0 0 3 6 (-35992111396689) false).map Grid.toRows)
def box12112_7_gram196_left : Option (Grid 12) := box12112_7_gram196_leftRows.map Grid.ofRows
theorem box12112_7_gram196_left_eq : splitChild? row12112Orientation.signs box12112_7_gram196_run0 0 0 3 6 (-35992111396689) false = box12112_7_gram196_left := by decide +kernel

def box12112_7_gram196_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_7_gram196_run0 0 0 3 6 (-35992111396689) true).map Grid.toRows)
def box12112_7_gram196_right : Option (Grid 12) := box12112_7_gram196_rightRows.map Grid.ofRows
theorem box12112_7_gram196_right_eq : splitChild? row12112Orientation.signs box12112_7_gram196_run0 0 0 3 6 (-35992111396689) true = box12112_7_gram196_right := by decide +kernel

theorem box12112_7_gram304_run : box12112_7_gram0_right.bind (run row12112Orientation.signs 0 0x0) = box12112_7_gram0_right :=
  run_from_zero row12112Orientation.signs 0 box12112_7_gram0_right

def box12112_7_gram304_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_7_gram0_right 0 0 3 6 (108762531501071) false).map Grid.toRows)
def box12112_7_gram304_left : Option (Grid 12) := box12112_7_gram304_leftRows.map Grid.ofRows
theorem box12112_7_gram304_left_eq : splitChild? row12112Orientation.signs box12112_7_gram0_right 0 0 3 6 (108762531501071) false = box12112_7_gram304_left := by decide +kernel

def box12112_7_gram304_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_7_gram0_right 0 0 3 6 (108762531501071) true).map Grid.toRows)
def box12112_7_gram304_right : Option (Grid 12) := box12112_7_gram304_rightRows.map Grid.ofRows
theorem box12112_7_gram304_right_eq : splitChild? row12112Orientation.signs box12112_7_gram0_right 0 0 3 6 (108762531501071) true = box12112_7_gram304_right := by decide +kernel

theorem box12112_7_gram305_run : box12112_7_gram304_left.bind (run row12112Orientation.signs 0 0x0) = box12112_7_gram304_left :=
  run_from_zero row12112Orientation.signs 0 box12112_7_gram304_left

def box12112_7_gram305_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_7_gram304_left 0 0 2 8 (-111315993433103) false).map Grid.toRows)
def box12112_7_gram305_left : Option (Grid 12) := box12112_7_gram305_leftRows.map Grid.ofRows
theorem box12112_7_gram305_left_eq : splitChild? row12112Orientation.signs box12112_7_gram304_left 0 0 2 8 (-111315993433103) false = box12112_7_gram305_left := by decide +kernel

def box12112_7_gram305_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_7_gram304_left 0 0 2 8 (-111315993433103) true).map Grid.toRows)
def box12112_7_gram305_right : Option (Grid 12) := box12112_7_gram305_rightRows.map Grid.ofRows
theorem box12112_7_gram305_right_eq : splitChild? row12112Orientation.signs box12112_7_gram304_left 0 0 2 8 (-111315993433103) true = box12112_7_gram305_right := by decide +kernel

def box12112_7_gram306_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_7_gram305_left.bind (run row12112Orientation.signs 1 0x3280))).map Grid.toRows)
def box12112_7_gram306_run0 : Option (Grid 12) := box12112_7_gram306_run0Rows.map Grid.ofRows
theorem box12112_7_gram306_run0_eq : (box12112_7_gram305_left.bind (run row12112Orientation.signs 1 0x3280)) = box12112_7_gram306_run0 := by decide +kernel

theorem box12112_7_gram306_run : box12112_7_gram305_left.bind (run row12112Orientation.signs 1 0x3280) = box12112_7_gram306_run0 :=
  box12112_7_gram306_run0_eq

def box12112_7_gram306_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_7_gram306_run0 0 0 2 3 (77521922364859) false).map Grid.toRows)
def box12112_7_gram306_left : Option (Grid 12) := box12112_7_gram306_leftRows.map Grid.ofRows
theorem box12112_7_gram306_left_eq : splitChild? row12112Orientation.signs box12112_7_gram306_run0 0 0 2 3 (77521922364859) false = box12112_7_gram306_left := by decide +kernel

def box12112_7_gram306_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_7_gram306_run0 0 0 2 3 (77521922364859) true).map Grid.toRows)
def box12112_7_gram306_right : Option (Grid 12) := box12112_7_gram306_rightRows.map Grid.ofRows
theorem box12112_7_gram306_right_eq : splitChild? row12112Orientation.signs box12112_7_gram306_run0 0 0 2 3 (77521922364859) true = box12112_7_gram306_right := by decide +kernel

theorem box12112_7_gram307_run : box12112_7_gram306_left.bind (run row12112Orientation.signs 0 0x0) = box12112_7_gram306_left :=
  run_from_zero row12112Orientation.signs 0 box12112_7_gram306_left

def box12112_7_gram307_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_7_gram306_left 0 0 3 6 (60510983868484) false).map Grid.toRows)
def box12112_7_gram307_left : Option (Grid 12) := box12112_7_gram307_leftRows.map Grid.ofRows
theorem box12112_7_gram307_left_eq : splitChild? row12112Orientation.signs box12112_7_gram306_left 0 0 3 6 (60510983868484) false = box12112_7_gram307_left := by decide +kernel

def box12112_7_gram307_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_7_gram306_left 0 0 3 6 (60510983868484) true).map Grid.toRows)
def box12112_7_gram307_right : Option (Grid 12) := box12112_7_gram307_rightRows.map Grid.ofRows
theorem box12112_7_gram307_right_eq : splitChild? row12112Orientation.signs box12112_7_gram306_left 0 0 3 6 (60510983868484) true = box12112_7_gram307_right := by decide +kernel

def box12112_7_gram308_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_7_gram307_left.bind (run row12112Orientation.signs 2 0x61306032))).map Grid.toRows)
def box12112_7_gram308_run0 : Option (Grid 12) := box12112_7_gram308_run0Rows.map Grid.ofRows
theorem box12112_7_gram308_run0_eq : (box12112_7_gram307_left.bind (run row12112Orientation.signs 2 0x61306032)) = box12112_7_gram308_run0 := by decide +kernel

theorem box12112_7_gram308_run : box12112_7_gram307_left.bind (run row12112Orientation.signs 2 0x61306032) = box12112_7_gram308_run0 :=
  box12112_7_gram308_run0_eq

def box12112_7_gram308_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_7_gram308_run0 0 0 2 8 (-158290810099674) false).map Grid.toRows)
def box12112_7_gram308_left : Option (Grid 12) := box12112_7_gram308_leftRows.map Grid.ofRows
theorem box12112_7_gram308_left_eq : splitChild? row12112Orientation.signs box12112_7_gram308_run0 0 0 2 8 (-158290810099674) false = box12112_7_gram308_left := by decide +kernel

def box12112_7_gram308_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_7_gram308_run0 0 0 2 8 (-158290810099674) true).map Grid.toRows)
def box12112_7_gram308_right : Option (Grid 12) := box12112_7_gram308_rightRows.map Grid.ofRows
theorem box12112_7_gram308_right_eq : splitChild? row12112Orientation.signs box12112_7_gram308_run0 0 0 2 8 (-158290810099674) true = box12112_7_gram308_right := by decide +kernel

theorem box12112_7_gram433_run : box12112_7_gram305_right.bind (run row12112Orientation.signs 0 0x0) = box12112_7_gram305_right :=
  run_from_zero row12112Orientation.signs 0 box12112_7_gram305_right

def box12112_7_gram433_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_7_gram305_right 0 0 2 3 (83627175105542) false).map Grid.toRows)
def box12112_7_gram433_left : Option (Grid 12) := box12112_7_gram433_leftRows.map Grid.ofRows
theorem box12112_7_gram433_left_eq : splitChild? row12112Orientation.signs box12112_7_gram305_right 0 0 2 3 (83627175105542) false = box12112_7_gram433_left := by decide +kernel

def box12112_7_gram433_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_7_gram305_right 0 0 2 3 (83627175105542) true).map Grid.toRows)
def box12112_7_gram433_right : Option (Grid 12) := box12112_7_gram433_rightRows.map Grid.ofRows
theorem box12112_7_gram433_right_eq : splitChild? row12112Orientation.signs box12112_7_gram305_right 0 0 2 3 (83627175105542) true = box12112_7_gram433_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order12StressFaces
