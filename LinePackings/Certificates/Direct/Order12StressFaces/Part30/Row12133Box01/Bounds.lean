module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12133Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12133Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 12133 on coherence interval 1

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box12133_1_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row12133Pattern row12133Cuts (204157319045446, 204526754952379)))).map Grid.toRows)
def box12133_1_start : Option (Grid 12) := box12133_1_startRows.map Grid.ofRows
theorem box12133_1_start_eq : (some (angleStart row12133Pattern row12133Cuts (204157319045446, 204526754952379))) = box12133_1_start := by decide +kernel

def box12133_1_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_1_start.bind (run row12133Orientation.signs 13 0x612032102130321021303210213032102130321084b9b083b173))).map Grid.toRows)
def box12133_1_gram0_run0 : Option (Grid 12) := box12133_1_gram0_run0Rows.map Grid.ofRows
theorem box12133_1_gram0_run0_eq : (box12133_1_start.bind (run row12133Orientation.signs 13 0x612032102130321021303210213032102130321084b9b083b173)) = box12133_1_gram0_run0 := by decide +kernel

theorem box12133_1_gram0_run : box12133_1_start.bind (run row12133Orientation.signs 13 0x612032102130321021303210213032102130321084b9b083b173) = box12133_1_gram0_run0 :=
  box12133_1_gram0_run0_eq

def box12133_1_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_1_gram0_run0 0 0 1 10 (109603744591009) false).map Grid.toRows)
def box12133_1_gram0_left : Option (Grid 12) := box12133_1_gram0_leftRows.map Grid.ofRows
theorem box12133_1_gram0_left_eq : splitChild? row12133Orientation.signs box12133_1_gram0_run0 0 0 1 10 (109603744591009) false = box12133_1_gram0_left := by decide +kernel

def box12133_1_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_1_gram0_run0 0 0 1 10 (109603744591009) true).map Grid.toRows)
def box12133_1_gram0_right : Option (Grid 12) := box12133_1_gram0_rightRows.map Grid.ofRows
theorem box12133_1_gram0_right_eq : splitChild? row12133Orientation.signs box12133_1_gram0_run0 0 0 1 10 (109603744591009) true = box12133_1_gram0_right := by decide +kernel

theorem box12133_1_gram1_run : box12133_1_gram0_left.bind (run row12133Orientation.signs 0 0x0) = box12133_1_gram0_left :=
  run_from_zero row12133Orientation.signs 0 box12133_1_gram0_left

def box12133_1_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_1_gram0_left 0 0 1 8 (112005162850217) false).map Grid.toRows)
def box12133_1_gram1_left : Option (Grid 12) := box12133_1_gram1_leftRows.map Grid.ofRows
theorem box12133_1_gram1_left_eq : splitChild? row12133Orientation.signs box12133_1_gram0_left 0 0 1 8 (112005162850217) false = box12133_1_gram1_left := by decide +kernel

def box12133_1_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_1_gram0_left 0 0 1 8 (112005162850217) true).map Grid.toRows)
def box12133_1_gram1_right : Option (Grid 12) := box12133_1_gram1_rightRows.map Grid.ofRows
theorem box12133_1_gram1_right_eq : splitChild? row12133Orientation.signs box12133_1_gram0_left 0 0 1 8 (112005162850217) true = box12133_1_gram1_right := by decide +kernel

theorem box12133_1_gram2_run : box12133_1_gram1_left.bind (run row12133Orientation.signs 0 0x0) = box12133_1_gram1_left :=
  run_from_zero row12133Orientation.signs 0 box12133_1_gram1_left

def box12133_1_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_1_gram1_left 0 0 4 8 (93639293047800) false).map Grid.toRows)
def box12133_1_gram2_left : Option (Grid 12) := box12133_1_gram2_leftRows.map Grid.ofRows
theorem box12133_1_gram2_left_eq : splitChild? row12133Orientation.signs box12133_1_gram1_left 0 0 4 8 (93639293047800) false = box12133_1_gram2_left := by decide +kernel

def box12133_1_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_1_gram1_left 0 0 4 8 (93639293047800) true).map Grid.toRows)
def box12133_1_gram2_right : Option (Grid 12) := box12133_1_gram2_rightRows.map Grid.ofRows
theorem box12133_1_gram2_right_eq : splitChild? row12133Orientation.signs box12133_1_gram1_left 0 0 4 8 (93639293047800) true = box12133_1_gram2_right := by decide +kernel

def box12133_1_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_1_gram2_left.bind (run row12133Orientation.signs 1 0x4081))).map Grid.toRows)
def box12133_1_gram3_run0 : Option (Grid 12) := box12133_1_gram3_run0Rows.map Grid.ofRows
theorem box12133_1_gram3_run0_eq : (box12133_1_gram2_left.bind (run row12133Orientation.signs 1 0x4081)) = box12133_1_gram3_run0 := by decide +kernel

theorem box12133_1_gram3_run : box12133_1_gram2_left.bind (run row12133Orientation.signs 1 0x4081) = box12133_1_gram3_run0 :=
  box12133_1_gram3_run0_eq

def box12133_1_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_1_gram3_run0 0 0 1 10 (62142239410324) false).map Grid.toRows)
def box12133_1_gram3_left : Option (Grid 12) := box12133_1_gram3_leftRows.map Grid.ofRows
theorem box12133_1_gram3_left_eq : splitChild? row12133Orientation.signs box12133_1_gram3_run0 0 0 1 10 (62142239410324) false = box12133_1_gram3_left := by decide +kernel

def box12133_1_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_1_gram3_run0 0 0 1 10 (62142239410324) true).map Grid.toRows)
def box12133_1_gram3_right : Option (Grid 12) := box12133_1_gram3_rightRows.map Grid.ofRows
theorem box12133_1_gram3_right_eq : splitChild? row12133Orientation.signs box12133_1_gram3_run0 0 0 1 10 (62142239410324) true = box12133_1_gram3_right := by decide +kernel

theorem box12133_1_gram55_run : box12133_1_gram1_right.bind (run row12133Orientation.signs 0 0x0) = box12133_1_gram1_right :=
  run_from_zero row12133Orientation.signs 0 box12133_1_gram1_right

def box12133_1_gram55_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_1_gram1_right 0 0 4 8 (93639293047800) false).map Grid.toRows)
def box12133_1_gram55_left : Option (Grid 12) := box12133_1_gram55_leftRows.map Grid.ofRows
theorem box12133_1_gram55_left_eq : splitChild? row12133Orientation.signs box12133_1_gram1_right 0 0 4 8 (93639293047800) false = box12133_1_gram55_left := by decide +kernel

def box12133_1_gram55_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_1_gram1_right 0 0 4 8 (93639293047800) true).map Grid.toRows)
def box12133_1_gram55_right : Option (Grid 12) := box12133_1_gram55_rightRows.map Grid.ofRows
theorem box12133_1_gram55_right_eq : splitChild? row12133Orientation.signs box12133_1_gram1_right 0 0 4 8 (93639293047800) true = box12133_1_gram55_right := by decide +kernel

theorem box12133_1_gram56_run : box12133_1_gram55_left.bind (run row12133Orientation.signs 0 0x0) = box12133_1_gram55_left :=
  run_from_zero row12133Orientation.signs 0 box12133_1_gram55_left

def box12133_1_gram56_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_1_gram55_left 0 0 1 10 (62142239410324) false).map Grid.toRows)
def box12133_1_gram56_left : Option (Grid 12) := box12133_1_gram56_leftRows.map Grid.ofRows
theorem box12133_1_gram56_left_eq : splitChild? row12133Orientation.signs box12133_1_gram55_left 0 0 1 10 (62142239410324) false = box12133_1_gram56_left := by decide +kernel

def box12133_1_gram56_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_1_gram55_left 0 0 1 10 (62142239410324) true).map Grid.toRows)
def box12133_1_gram56_right : Option (Grid 12) := box12133_1_gram56_rightRows.map Grid.ofRows
theorem box12133_1_gram56_right_eq : splitChild? row12133Orientation.signs box12133_1_gram55_left 0 0 1 10 (62142239410324) true = box12133_1_gram56_right := by decide +kernel

theorem box12133_1_gram57_run : box12133_1_gram56_left.bind (run row12133Orientation.signs 0 0x0) = box12133_1_gram56_left :=
  run_from_zero row12133Orientation.signs 0 box12133_1_gram56_left

def box12133_1_gram57_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_1_gram56_left 0 0 1 8 (158265958901298) false).map Grid.toRows)
def box12133_1_gram57_left : Option (Grid 12) := box12133_1_gram57_leftRows.map Grid.ofRows
theorem box12133_1_gram57_left_eq : splitChild? row12133Orientation.signs box12133_1_gram56_left 0 0 1 8 (158265958901298) false = box12133_1_gram57_left := by decide +kernel

def box12133_1_gram57_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_1_gram56_left 0 0 1 8 (158265958901298) true).map Grid.toRows)
def box12133_1_gram57_right : Option (Grid 12) := box12133_1_gram57_rightRows.map Grid.ofRows
theorem box12133_1_gram57_right_eq : splitChild? row12133Orientation.signs box12133_1_gram56_left 0 0 1 8 (158265958901298) true = box12133_1_gram57_right := by decide +kernel

def box12133_1_gram150_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_1_gram0_right.bind (run row12133Orientation.signs 3 0x91a451a4a041))).map Grid.toRows)
def box12133_1_gram150_run0 : Option (Grid 12) := box12133_1_gram150_run0Rows.map Grid.ofRows
theorem box12133_1_gram150_run0_eq : (box12133_1_gram0_right.bind (run row12133Orientation.signs 3 0x91a451a4a041)) = box12133_1_gram150_run0 := by decide +kernel

theorem box12133_1_gram150_run : box12133_1_gram0_right.bind (run row12133Orientation.signs 3 0x91a451a4a041) = box12133_1_gram150_run0 :=
  box12133_1_gram150_run0_eq

def box12133_1_gram150_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_1_gram150_run0 0 0 1 8 (112005162850217) false).map Grid.toRows)
def box12133_1_gram150_left : Option (Grid 12) := box12133_1_gram150_leftRows.map Grid.ofRows
theorem box12133_1_gram150_left_eq : splitChild? row12133Orientation.signs box12133_1_gram150_run0 0 0 1 8 (112005162850217) false = box12133_1_gram150_left := by decide +kernel

def box12133_1_gram150_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_1_gram150_run0 0 0 1 8 (112005162850217) true).map Grid.toRows)
def box12133_1_gram150_right : Option (Grid 12) := box12133_1_gram150_rightRows.map Grid.ofRows
theorem box12133_1_gram150_right_eq : splitChild? row12133Orientation.signs box12133_1_gram150_run0 0 0 1 8 (112005162850217) true = box12133_1_gram150_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order12StressFaces
