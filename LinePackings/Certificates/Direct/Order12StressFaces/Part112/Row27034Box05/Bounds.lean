module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part112.Row27034Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part112.Row27034Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 27034 on coherence interval 5

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box27034_5_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row27034Pattern row27034Cuts (205635062673177, 206004498580110)))).map Grid.toRows)
def box27034_5_start : Option (Grid 12) := box27034_5_startRows.map Grid.ofRows
theorem box27034_5_start_eq : (some (angleStart row27034Pattern row27034Cuts (205635062673177, 206004498580110))) = box27034_5_start := by decide +kernel

def box27034_5_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_5_start.bind (run row27034Orientation.signs 11 0x213032104230213032102130321021303210b0512130))).map Grid.toRows)
def box27034_5_gram0_run0 : Option (Grid 12) := box27034_5_gram0_run0Rows.map Grid.ofRows
theorem box27034_5_gram0_run0_eq : (box27034_5_start.bind (run row27034Orientation.signs 11 0x213032104230213032102130321021303210b0512130)) = box27034_5_gram0_run0 := by decide +kernel

theorem box27034_5_gram0_run : box27034_5_start.bind (run row27034Orientation.signs 11 0x213032104230213032102130321021303210b0512130) = box27034_5_gram0_run0 :=
  box27034_5_gram0_run0_eq

def box27034_5_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_5_gram0_run0 0 0 0 11 (16399976435586) false).map Grid.toRows)
def box27034_5_gram0_left : Option (Grid 12) := box27034_5_gram0_leftRows.map Grid.ofRows
theorem box27034_5_gram0_left_eq : splitChild? row27034Orientation.signs box27034_5_gram0_run0 0 0 0 11 (16399976435586) false = box27034_5_gram0_left := by decide +kernel

def box27034_5_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_5_gram0_run0 0 0 0 11 (16399976435586) true).map Grid.toRows)
def box27034_5_gram0_right : Option (Grid 12) := box27034_5_gram0_rightRows.map Grid.ofRows
theorem box27034_5_gram0_right_eq : splitChild? row27034Orientation.signs box27034_5_gram0_run0 0 0 0 11 (16399976435586) true = box27034_5_gram0_right := by decide +kernel

theorem box27034_5_gram1_run : box27034_5_gram0_left.bind (run row27034Orientation.signs 0 0x0) = box27034_5_gram0_left :=
  run_from_zero row27034Orientation.signs 0 box27034_5_gram0_left

def box27034_5_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_5_gram0_left 0 0 0 11 (-78402284636676) false).map Grid.toRows)
def box27034_5_gram1_left : Option (Grid 12) := box27034_5_gram1_leftRows.map Grid.ofRows
theorem box27034_5_gram1_left_eq : splitChild? row27034Orientation.signs box27034_5_gram0_left 0 0 0 11 (-78402284636676) false = box27034_5_gram1_left := by decide +kernel

def box27034_5_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_5_gram0_left 0 0 0 11 (-78402284636676) true).map Grid.toRows)
def box27034_5_gram1_right : Option (Grid 12) := box27034_5_gram1_rightRows.map Grid.ofRows
theorem box27034_5_gram1_right_eq : splitChild? row27034Orientation.signs box27034_5_gram0_left 0 0 0 11 (-78402284636676) true = box27034_5_gram1_right := by decide +kernel

theorem box27034_5_gram7_run : box27034_5_gram1_right.bind (run row27034Orientation.signs 0 0x0) = box27034_5_gram1_right :=
  run_from_zero row27034Orientation.signs 0 box27034_5_gram1_right

def box27034_5_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_5_gram1_right 0 0 4 6 (-112494026408898) false).map Grid.toRows)
def box27034_5_gram7_left : Option (Grid 12) := box27034_5_gram7_leftRows.map Grid.ofRows
theorem box27034_5_gram7_left_eq : splitChild? row27034Orientation.signs box27034_5_gram1_right 0 0 4 6 (-112494026408898) false = box27034_5_gram7_left := by decide +kernel

def box27034_5_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_5_gram1_right 0 0 4 6 (-112494026408898) true).map Grid.toRows)
def box27034_5_gram7_right : Option (Grid 12) := box27034_5_gram7_rightRows.map Grid.ofRows
theorem box27034_5_gram7_right_eq : splitChild? row27034Orientation.signs box27034_5_gram1_right 0 0 4 6 (-112494026408898) true = box27034_5_gram7_right := by decide +kernel

theorem box27034_5_gram110_run : box27034_5_gram0_right.bind (run row27034Orientation.signs 0 0x0) = box27034_5_gram0_right :=
  run_from_zero row27034Orientation.signs 0 box27034_5_gram0_right

def box27034_5_gram110_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_5_gram0_right 0 0 0 11 (111202237507848) false).map Grid.toRows)
def box27034_5_gram110_left : Option (Grid 12) := box27034_5_gram110_leftRows.map Grid.ofRows
theorem box27034_5_gram110_left_eq : splitChild? row27034Orientation.signs box27034_5_gram0_right 0 0 0 11 (111202237507848) false = box27034_5_gram110_left := by decide +kernel

def box27034_5_gram110_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_5_gram0_right 0 0 0 11 (111202237507848) true).map Grid.toRows)
def box27034_5_gram110_right : Option (Grid 12) := box27034_5_gram110_rightRows.map Grid.ofRows
theorem box27034_5_gram110_right_eq : splitChild? row27034Orientation.signs box27034_5_gram0_right 0 0 0 11 (111202237507848) true = box27034_5_gram110_right := by decide +kernel

theorem box27034_5_gram111_run : box27034_5_gram110_left.bind (run row27034Orientation.signs 0 0x0) = box27034_5_gram110_left :=
  run_from_zero row27034Orientation.signs 0 box27034_5_gram110_left

def box27034_5_gram111_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_5_gram110_left 0 0 0 6 (112494026408898) false).map Grid.toRows)
def box27034_5_gram111_left : Option (Grid 12) := box27034_5_gram111_leftRows.map Grid.ofRows
theorem box27034_5_gram111_left_eq : splitChild? row27034Orientation.signs box27034_5_gram110_left 0 0 0 6 (112494026408898) false = box27034_5_gram111_left := by decide +kernel

def box27034_5_gram111_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_5_gram110_left 0 0 0 6 (112494026408898) true).map Grid.toRows)
def box27034_5_gram111_right : Option (Grid 12) := box27034_5_gram111_rightRows.map Grid.ofRows
theorem box27034_5_gram111_right_eq : splitChild? row27034Orientation.signs box27034_5_gram110_left 0 0 0 6 (112494026408898) true = box27034_5_gram111_right := by decide +kernel

def box27034_5_gram201_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_5_gram111_right.bind (run row27034Orientation.signs 1 0x6120))).map Grid.toRows)
def box27034_5_gram201_run0 : Option (Grid 12) := box27034_5_gram201_run0Rows.map Grid.ofRows
theorem box27034_5_gram201_run0_eq : (box27034_5_gram111_right.bind (run row27034Orientation.signs 1 0x6120)) = box27034_5_gram201_run0 := by decide +kernel

theorem box27034_5_gram201_run : box27034_5_gram111_right.bind (run row27034Orientation.signs 1 0x6120) = box27034_5_gram201_run0 :=
  box27034_5_gram201_run0_eq

def box27034_5_gram201_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_5_gram201_run0 0 0 4 6 (-112494026408898) false).map Grid.toRows)
def box27034_5_gram201_left : Option (Grid 12) := box27034_5_gram201_leftRows.map Grid.ofRows
theorem box27034_5_gram201_left_eq : splitChild? row27034Orientation.signs box27034_5_gram201_run0 0 0 4 6 (-112494026408898) false = box27034_5_gram201_left := by decide +kernel

def box27034_5_gram201_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_5_gram201_run0 0 0 4 6 (-112494026408898) true).map Grid.toRows)
def box27034_5_gram201_right : Option (Grid 12) := box27034_5_gram201_rightRows.map Grid.ofRows
theorem box27034_5_gram201_right_eq : splitChild? row27034Orientation.signs box27034_5_gram201_run0 0 0 4 6 (-112494026408898) true = box27034_5_gram201_right := by decide +kernel

theorem box27034_5_gram330_run : box27034_5_gram110_right.bind (run row27034Orientation.signs 0 0x0) = box27034_5_gram110_right :=
  run_from_zero row27034Orientation.signs 0 box27034_5_gram110_right

def box27034_5_gram330_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_5_gram110_right 0 0 0 6 (112494026408898) false).map Grid.toRows)
def box27034_5_gram330_left : Option (Grid 12) := box27034_5_gram330_leftRows.map Grid.ofRows
theorem box27034_5_gram330_left_eq : splitChild? row27034Orientation.signs box27034_5_gram110_right 0 0 0 6 (112494026408898) false = box27034_5_gram330_left := by decide +kernel

def box27034_5_gram330_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_5_gram110_right 0 0 0 6 (112494026408898) true).map Grid.toRows)
def box27034_5_gram330_right : Option (Grid 12) := box27034_5_gram330_rightRows.map Grid.ofRows
theorem box27034_5_gram330_right_eq : splitChild? row27034Orientation.signs box27034_5_gram110_right 0 0 0 6 (112494026408898) true = box27034_5_gram330_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order12StressFaces
