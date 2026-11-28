module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part112.Row27031Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part112.Row27031Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 27031 on coherence interval 1

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box27031_1_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row27031Pattern row27031Cuts (204157319045446, 204526754952379)))).map Grid.toRows)
def box27031_1_start : Option (Grid 12) := box27031_1_startRows.map Grid.ofRows
theorem box27031_1_start_eq : (some (angleStart row27031Pattern row27031Cuts (204157319045446, 204526754952379))) = box27031_1_start := by decide +kernel

def box27031_1_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_1_start.bind (run row27031Orientation.signs 6 0x423021303210213032102130))).map Grid.toRows)
def box27031_1_gram0_run0 : Option (Grid 12) := box27031_1_gram0_run0Rows.map Grid.ofRows
theorem box27031_1_gram0_run0_eq : (box27031_1_start.bind (run row27031Orientation.signs 6 0x423021303210213032102130)) = box27031_1_gram0_run0 := by decide +kernel

theorem box27031_1_gram0_run : box27031_1_start.bind (run row27031Orientation.signs 6 0x423021303210213032102130) = box27031_1_gram0_run0 :=
  box27031_1_gram0_run0_eq

def box27031_1_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_1_gram0_run0 0 0 0 10 (-13369673883156) false).map Grid.toRows)
def box27031_1_gram0_left : Option (Grid 12) := box27031_1_gram0_leftRows.map Grid.ofRows
theorem box27031_1_gram0_left_eq : splitChild? row27031Orientation.signs box27031_1_gram0_run0 0 0 0 10 (-13369673883156) false = box27031_1_gram0_left := by decide +kernel

def box27031_1_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_1_gram0_run0 0 0 0 10 (-13369673883156) true).map Grid.toRows)
def box27031_1_gram0_right : Option (Grid 12) := box27031_1_gram0_rightRows.map Grid.ofRows
theorem box27031_1_gram0_right_eq : splitChild? row27031Orientation.signs box27031_1_gram0_run0 0 0 0 10 (-13369673883156) true = box27031_1_gram0_right := by decide +kernel

theorem box27031_1_gram1_run : box27031_1_gram0_left.bind (run row27031Orientation.signs 0 0x0) = box27031_1_gram0_left :=
  run_from_zero row27031Orientation.signs 0 box27031_1_gram0_left

def box27031_1_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_1_gram0_left 0 0 0 10 (-108948214417768) false).map Grid.toRows)
def box27031_1_gram1_left : Option (Grid 12) := box27031_1_gram1_leftRows.map Grid.ofRows
theorem box27031_1_gram1_left_eq : splitChild? row27031Orientation.signs box27031_1_gram0_left 0 0 0 10 (-108948214417768) false = box27031_1_gram1_left := by decide +kernel

def box27031_1_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_1_gram0_left 0 0 0 10 (-108948214417768) true).map Grid.toRows)
def box27031_1_gram1_right : Option (Grid 12) := box27031_1_gram1_rightRows.map Grid.ofRows
theorem box27031_1_gram1_right_eq : splitChild? row27031Orientation.signs box27031_1_gram0_left 0 0 0 10 (-108948214417768) true = box27031_1_gram1_right := by decide +kernel

theorem box27031_1_gram2_run : box27031_1_gram1_left.bind (run row27031Orientation.signs 0 0x0) = box27031_1_gram1_left :=
  run_from_zero row27031Orientation.signs 0 box27031_1_gram1_left

def box27031_1_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_1_gram1_left 0 0 0 7 (109603744591009) false).map Grid.toRows)
def box27031_1_gram2_left : Option (Grid 12) := box27031_1_gram2_leftRows.map Grid.ofRows
theorem box27031_1_gram2_left_eq : splitChild? row27031Orientation.signs box27031_1_gram1_left 0 0 0 7 (109603744591009) false = box27031_1_gram2_left := by decide +kernel

def box27031_1_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_1_gram1_left 0 0 0 7 (109603744591009) true).map Grid.toRows)
def box27031_1_gram2_right : Option (Grid 12) := box27031_1_gram2_rightRows.map Grid.ofRows
theorem box27031_1_gram2_right_eq : splitChild? row27031Orientation.signs box27031_1_gram1_left 0 0 0 7 (109603744591009) true = box27031_1_gram2_right := by decide +kernel

theorem box27031_1_gram131_run : box27031_1_gram1_right.bind (run row27031Orientation.signs 0 0x0) = box27031_1_gram1_right :=
  run_from_zero row27031Orientation.signs 0 box27031_1_gram1_right

def box27031_1_gram131_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_1_gram1_right 0 0 0 7 (109603744591009) false).map Grid.toRows)
def box27031_1_gram131_left : Option (Grid 12) := box27031_1_gram131_leftRows.map Grid.ofRows
theorem box27031_1_gram131_left_eq : splitChild? row27031Orientation.signs box27031_1_gram1_right 0 0 0 7 (109603744591009) false = box27031_1_gram131_left := by decide +kernel

def box27031_1_gram131_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_1_gram1_right 0 0 0 7 (109603744591009) true).map Grid.toRows)
def box27031_1_gram131_right : Option (Grid 12) := box27031_1_gram131_rightRows.map Grid.ofRows
theorem box27031_1_gram131_right_eq : splitChild? row27031Orientation.signs box27031_1_gram1_right 0 0 0 7 (109603744591009) true = box27031_1_gram131_right := by decide +kernel

def box27031_1_gram223_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_1_gram131_right.bind (run row27031Orientation.signs 1 0x7320))).map Grid.toRows)
def box27031_1_gram223_run0 : Option (Grid 12) := box27031_1_gram223_run0Rows.map Grid.ofRows
theorem box27031_1_gram223_run0_eq : (box27031_1_gram131_right.bind (run row27031Orientation.signs 1 0x7320)) = box27031_1_gram223_run0 := by decide +kernel

theorem box27031_1_gram223_run : box27031_1_gram131_right.bind (run row27031Orientation.signs 1 0x7320) = box27031_1_gram223_run0 :=
  box27031_1_gram223_run0_eq

def box27031_1_gram223_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_1_gram223_run0 0 0 4 7 (-109603744591010) false).map Grid.toRows)
def box27031_1_gram223_left : Option (Grid 12) := box27031_1_gram223_leftRows.map Grid.ofRows
theorem box27031_1_gram223_left_eq : splitChild? row27031Orientation.signs box27031_1_gram223_run0 0 0 4 7 (-109603744591010) false = box27031_1_gram223_left := by decide +kernel

def box27031_1_gram223_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_1_gram223_run0 0 0 4 7 (-109603744591010) true).map Grid.toRows)
def box27031_1_gram223_right : Option (Grid 12) := box27031_1_gram223_rightRows.map Grid.ofRows
theorem box27031_1_gram223_right_eq : splitChild? row27031Orientation.signs box27031_1_gram223_run0 0 0 4 7 (-109603744591010) true = box27031_1_gram223_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order12StressFaces
