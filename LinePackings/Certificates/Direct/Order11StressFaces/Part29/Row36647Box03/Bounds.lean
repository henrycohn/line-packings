module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Data

public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 36647 on coherence interval 3

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box36647_3_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row36647Pattern row36647Cuts (195507329128337, 195937194194333)))).map Grid.toRows)
def box36647_3_start : Option (Grid 11) := box36647_3_startRows.map Grid.ofRows
theorem box36647_3_start_eq : (some (angleStart row36647Pattern row36647Cuts (195507329128337, 195937194194333))) = box36647_3_start := by decide +kernel

def box36647_3_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_3_start.bind (run row36647Orientation.signs 1 0x3270))).map Grid.toRows)
def box36647_3_gram0_run0 : Option (Grid 11) := box36647_3_gram0_run0Rows.map Grid.ofRows
theorem box36647_3_gram0_run0_eq : (box36647_3_start.bind (run row36647Orientation.signs 1 0x3270)) = box36647_3_gram0_run0 := by decide +kernel

theorem box36647_3_gram0_run : box36647_3_start.bind (run row36647Orientation.signs 1 0x3270) = box36647_3_gram0_run0 :=
  box36647_3_gram0_run0_eq

def box36647_3_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_3_gram0_run0 0 0 4 5 (93026894887998) false).map Grid.toRows)
def box36647_3_gram0_left : Option (Grid 11) := box36647_3_gram0_leftRows.map Grid.ofRows
theorem box36647_3_gram0_left_eq : splitChild? row36647Orientation.signs box36647_3_gram0_run0 0 0 4 5 (93026894887998) false = box36647_3_gram0_left := by decide +kernel

def box36647_3_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_3_gram0_run0 0 0 4 5 (93026894887998) true).map Grid.toRows)
def box36647_3_gram0_right : Option (Grid 11) := box36647_3_gram0_rightRows.map Grid.ofRows
theorem box36647_3_gram0_right_eq : splitChild? row36647Orientation.signs box36647_3_gram0_run0 0 0 4 5 (93026894887998) true = box36647_3_gram0_right := by decide +kernel

def box36647_3_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_3_gram0_left.bind (run row36647Orientation.signs 1 0x4251))).map Grid.toRows)
def box36647_3_gram1_run0 : Option (Grid 11) := box36647_3_gram1_run0Rows.map Grid.ofRows
theorem box36647_3_gram1_run0_eq : (box36647_3_gram0_left.bind (run row36647Orientation.signs 1 0x4251)) = box36647_3_gram1_run0 := by decide +kernel

theorem box36647_3_gram1_run : box36647_3_gram0_left.bind (run row36647Orientation.signs 1 0x4251) = box36647_3_gram1_run0 :=
  box36647_3_gram1_run0_eq

def box36647_3_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_3_gram1_run0 0 0 4 6 (-93026894887999) false).map Grid.toRows)
def box36647_3_gram1_left : Option (Grid 11) := box36647_3_gram1_leftRows.map Grid.ofRows
theorem box36647_3_gram1_left_eq : splitChild? row36647Orientation.signs box36647_3_gram1_run0 0 0 4 6 (-93026894887999) false = box36647_3_gram1_left := by decide +kernel

def box36647_3_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_3_gram1_run0 0 0 4 6 (-93026894887999) true).map Grid.toRows)
def box36647_3_gram1_right : Option (Grid 11) := box36647_3_gram1_rightRows.map Grid.ofRows
theorem box36647_3_gram1_right_eq : splitChild? row36647Orientation.signs box36647_3_gram1_run0 0 0 4 6 (-93026894887999) true = box36647_3_gram1_right := by decide +kernel

theorem box36647_3_gram2_run : box36647_3_gram1_left.bind (run row36647Orientation.signs 0 0x0) = box36647_3_gram1_left :=
  run_from_zero row36647Orientation.signs 0 box36647_3_gram1_left

def box36647_3_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_3_gram1_left 0 0 5 6 (93026894887998) false).map Grid.toRows)
def box36647_3_gram2_left : Option (Grid 11) := box36647_3_gram2_leftRows.map Grid.ofRows
theorem box36647_3_gram2_left_eq : splitChild? row36647Orientation.signs box36647_3_gram1_left 0 0 5 6 (93026894887998) false = box36647_3_gram2_left := by decide +kernel

def box36647_3_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_3_gram1_left 0 0 5 6 (93026894887998) true).map Grid.toRows)
def box36647_3_gram2_right : Option (Grid 11) := box36647_3_gram2_rightRows.map Grid.ofRows
theorem box36647_3_gram2_right_eq : splitChild? row36647Orientation.signs box36647_3_gram1_left 0 0 5 6 (93026894887998) true = box36647_3_gram2_right := by decide +kernel

def box36647_3_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_3_gram2_left.bind (run row36647Orientation.signs 1 0xa265))).map Grid.toRows)
def box36647_3_gram3_run0 : Option (Grid 11) := box36647_3_gram3_run0Rows.map Grid.ofRows
theorem box36647_3_gram3_run0_eq : (box36647_3_gram2_left.bind (run row36647Orientation.signs 1 0xa265)) = box36647_3_gram3_run0 := by decide +kernel

theorem box36647_3_gram3_run : box36647_3_gram2_left.bind (run row36647Orientation.signs 1 0xa265) = box36647_3_gram3_run0 :=
  box36647_3_gram3_run0_eq

def box36647_3_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_3_gram3_run0 0 0 4 5 (41571745234831) false).map Grid.toRows)
def box36647_3_gram3_left : Option (Grid 11) := box36647_3_gram3_leftRows.map Grid.ofRows
theorem box36647_3_gram3_left_eq : splitChild? row36647Orientation.signs box36647_3_gram3_run0 0 0 4 5 (41571745234831) false = box36647_3_gram3_left := by decide +kernel

def box36647_3_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_3_gram3_run0 0 0 4 5 (41571745234831) true).map Grid.toRows)
def box36647_3_gram3_right : Option (Grid 11) := box36647_3_gram3_rightRows.map Grid.ofRows
theorem box36647_3_gram3_right_eq : splitChild? row36647Orientation.signs box36647_3_gram3_run0 0 0 4 5 (41571745234831) true = box36647_3_gram3_right := by decide +kernel

theorem box36647_3_gram4_run : box36647_3_gram3_left.bind (run row36647Orientation.signs 0 0x0) = box36647_3_gram3_left :=
  run_from_zero row36647Orientation.signs 0 box36647_3_gram3_left

def box36647_3_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_3_gram3_left 0 0 4 6 (-144482044541166) false).map Grid.toRows)
def box36647_3_gram4_left : Option (Grid 11) := box36647_3_gram4_leftRows.map Grid.ofRows
theorem box36647_3_gram4_left_eq : splitChild? row36647Orientation.signs box36647_3_gram3_left 0 0 4 6 (-144482044541166) false = box36647_3_gram4_left := by decide +kernel

def box36647_3_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_3_gram3_left 0 0 4 6 (-144482044541166) true).map Grid.toRows)
def box36647_3_gram4_right : Option (Grid 11) := box36647_3_gram4_rightRows.map Grid.ofRows
theorem box36647_3_gram4_right_eq : splitChild? row36647Orientation.signs box36647_3_gram3_left 0 0 4 6 (-144482044541166) true = box36647_3_gram4_right := by decide +kernel

theorem box36647_3_gram70_run : box36647_3_gram2_right.bind (run row36647Orientation.signs 0 0x0) = box36647_3_gram2_right :=
  run_from_zero row36647Orientation.signs 0 box36647_3_gram2_right

def box36647_3_gram70_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_3_gram2_right 0 0 5 6 (144482044541165) false).map Grid.toRows)
def box36647_3_gram70_left : Option (Grid 11) := box36647_3_gram70_leftRows.map Grid.ofRows
theorem box36647_3_gram70_left_eq : splitChild? row36647Orientation.signs box36647_3_gram2_right 0 0 5 6 (144482044541165) false = box36647_3_gram70_left := by decide +kernel

def box36647_3_gram70_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_3_gram2_right 0 0 5 6 (144482044541165) true).map Grid.toRows)
def box36647_3_gram70_right : Option (Grid 11) := box36647_3_gram70_rightRows.map Grid.ofRows
theorem box36647_3_gram70_right_eq : splitChild? row36647Orientation.signs box36647_3_gram2_right 0 0 5 6 (144482044541165) true = box36647_3_gram70_right := by decide +kernel

def box36647_3_gram71_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_3_gram70_left.bind (run row36647Orientation.signs 2 0x21a5a265))).map Grid.toRows)
def box36647_3_gram71_run0 : Option (Grid 11) := box36647_3_gram71_run0Rows.map Grid.ofRows
theorem box36647_3_gram71_run0_eq : (box36647_3_gram70_left.bind (run row36647Orientation.signs 2 0x21a5a265)) = box36647_3_gram71_run0 := by decide +kernel

theorem box36647_3_gram71_run : box36647_3_gram70_left.bind (run row36647Orientation.signs 2 0x21a5a265) = box36647_3_gram71_run0 :=
  box36647_3_gram71_run0_eq

def box36647_3_gram71_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_3_gram71_run0 0 0 4 5 (41571745234831) false).map Grid.toRows)
def box36647_3_gram71_left : Option (Grid 11) := box36647_3_gram71_leftRows.map Grid.ofRows
theorem box36647_3_gram71_left_eq : splitChild? row36647Orientation.signs box36647_3_gram71_run0 0 0 4 5 (41571745234831) false = box36647_3_gram71_left := by decide +kernel

def box36647_3_gram71_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_3_gram71_run0 0 0 4 5 (41571745234831) true).map Grid.toRows)
def box36647_3_gram71_right : Option (Grid 11) := box36647_3_gram71_rightRows.map Grid.ofRows
theorem box36647_3_gram71_right_eq : splitChild? row36647Orientation.signs box36647_3_gram71_run0 0 0 4 5 (41571745234831) true = box36647_3_gram71_right := by decide +kernel

theorem box36647_3_gram107_run : box36647_3_gram71_right.bind (run row36647Orientation.signs 0 0x0) = box36647_3_gram71_right :=
  run_from_zero row36647Orientation.signs 0 box36647_3_gram71_right

def box36647_3_gram107_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_3_gram71_right 0 0 4 6 (-144482044541166) false).map Grid.toRows)
def box36647_3_gram107_left : Option (Grid 11) := box36647_3_gram107_leftRows.map Grid.ofRows
theorem box36647_3_gram107_left_eq : splitChild? row36647Orientation.signs box36647_3_gram71_right 0 0 4 6 (-144482044541166) false = box36647_3_gram107_left := by decide +kernel

def box36647_3_gram107_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_3_gram71_right 0 0 4 6 (-144482044541166) true).map Grid.toRows)
def box36647_3_gram107_right : Option (Grid 11) := box36647_3_gram107_rightRows.map Grid.ofRows
theorem box36647_3_gram107_right_eq : splitChild? row36647Orientation.signs box36647_3_gram71_right 0 0 4 6 (-144482044541166) true = box36647_3_gram107_right := by decide +kernel

def box36647_3_gram108_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_3_gram107_left.bind (run row36647Orientation.signs 1 0xa496))).map Grid.toRows)
def box36647_3_gram108_run0 : Option (Grid 11) := box36647_3_gram108_run0Rows.map Grid.ofRows
theorem box36647_3_gram108_run0_eq : (box36647_3_gram107_left.bind (run row36647Orientation.signs 1 0xa496)) = box36647_3_gram108_run0 := by decide +kernel

theorem box36647_3_gram108_run : box36647_3_gram107_left.bind (run row36647Orientation.signs 1 0xa496) = box36647_3_gram108_run0 :=
  box36647_3_gram108_run0_eq

def box36647_3_gram108_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_3_gram108_run0 0 0 4 5 (67299320061414) false).map Grid.toRows)
def box36647_3_gram108_left : Option (Grid 11) := box36647_3_gram108_leftRows.map Grid.ofRows
theorem box36647_3_gram108_left_eq : splitChild? row36647Orientation.signs box36647_3_gram108_run0 0 0 4 5 (67299320061414) false = box36647_3_gram108_left := by decide +kernel

def box36647_3_gram108_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_3_gram108_run0 0 0 4 5 (67299320061414) true).map Grid.toRows)
def box36647_3_gram108_right : Option (Grid 11) := box36647_3_gram108_rightRows.map Grid.ofRows
theorem box36647_3_gram108_right_eq : splitChild? row36647Orientation.signs box36647_3_gram108_run0 0 0 4 5 (67299320061414) true = box36647_3_gram108_right := by decide +kernel

def box36647_3_gram150_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_3_gram70_right.bind (run row36647Orientation.signs 7 0x5062605295a69276506276526052))).map Grid.toRows)
def box36647_3_gram150_run0 : Option (Grid 11) := box36647_3_gram150_run0Rows.map Grid.ofRows
theorem box36647_3_gram150_run0_eq : (box36647_3_gram70_right.bind (run row36647Orientation.signs 7 0x5062605295a69276506276526052)) = box36647_3_gram150_run0 := by decide +kernel

theorem box36647_3_gram150_run : box36647_3_gram70_right.bind (run row36647Orientation.signs 7 0x5062605295a69276506276526052) = box36647_3_gram150_run0 :=
  box36647_3_gram150_run0_eq

def box36647_3_gram150_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_3_gram150_run0 0 0 4 5 (41571745234831) false).map Grid.toRows)
def box36647_3_gram150_left : Option (Grid 11) := box36647_3_gram150_leftRows.map Grid.ofRows
theorem box36647_3_gram150_left_eq : splitChild? row36647Orientation.signs box36647_3_gram150_run0 0 0 4 5 (41571745234831) false = box36647_3_gram150_left := by decide +kernel

def box36647_3_gram150_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_3_gram150_run0 0 0 4 5 (41571745234831) true).map Grid.toRows)
def box36647_3_gram150_right : Option (Grid 11) := box36647_3_gram150_rightRows.map Grid.ofRows
theorem box36647_3_gram150_right_eq : splitChild? row36647Orientation.signs box36647_3_gram150_run0 0 0 4 5 (41571745234831) true = box36647_3_gram150_right := by decide +kernel

def box36647_3_gram151_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_3_gram150_left.bind (run row36647Orientation.signs 1 0xa451))).map Grid.toRows)
def box36647_3_gram151_run0 : Option (Grid 11) := box36647_3_gram151_run0Rows.map Grid.ofRows
theorem box36647_3_gram151_run0_eq : (box36647_3_gram150_left.bind (run row36647Orientation.signs 1 0xa451)) = box36647_3_gram151_run0 := by decide +kernel

theorem box36647_3_gram151_run : box36647_3_gram150_left.bind (run row36647Orientation.signs 1 0xa451) = box36647_3_gram151_run0 :=
  box36647_3_gram151_run0_eq

def box36647_3_gram151_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_3_gram151_run0 0 0 4 6 (-144482044541166) false).map Grid.toRows)
def box36647_3_gram151_left : Option (Grid 11) := box36647_3_gram151_leftRows.map Grid.ofRows
theorem box36647_3_gram151_left_eq : splitChild? row36647Orientation.signs box36647_3_gram151_run0 0 0 4 6 (-144482044541166) false = box36647_3_gram151_left := by decide +kernel

def box36647_3_gram151_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_3_gram151_run0 0 0 4 6 (-144482044541166) true).map Grid.toRows)
def box36647_3_gram151_right : Option (Grid 11) := box36647_3_gram151_rightRows.map Grid.ofRows
theorem box36647_3_gram151_right_eq : splitChild? row36647Orientation.signs box36647_3_gram151_run0 0 0 4 6 (-144482044541166) true = box36647_3_gram151_right := by decide +kernel

def box36647_3_gram152_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_3_gram151_left.bind (run row36647Orientation.signs 1 0x8694))).map Grid.toRows)
def box36647_3_gram152_run0 : Option (Grid 11) := box36647_3_gram152_run0Rows.map Grid.ofRows
theorem box36647_3_gram152_run0_eq : (box36647_3_gram151_left.bind (run row36647Orientation.signs 1 0x8694)) = box36647_3_gram152_run0 := by decide +kernel

theorem box36647_3_gram152_run : box36647_3_gram151_left.bind (run row36647Orientation.signs 1 0x8694) = box36647_3_gram152_run0 :=
  box36647_3_gram152_run0_eq

def box36647_3_gram152_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_3_gram152_run0 0 0 5 6 (170209619367749) false).map Grid.toRows)
def box36647_3_gram152_left : Option (Grid 11) := box36647_3_gram152_leftRows.map Grid.ofRows
theorem box36647_3_gram152_left_eq : splitChild? row36647Orientation.signs box36647_3_gram152_run0 0 0 5 6 (170209619367749) false = box36647_3_gram152_left := by decide +kernel

def box36647_3_gram152_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_3_gram152_run0 0 0 5 6 (170209619367749) true).map Grid.toRows)
def box36647_3_gram152_right : Option (Grid 11) := box36647_3_gram152_rightRows.map Grid.ofRows
theorem box36647_3_gram152_right_eq : splitChild? row36647Orientation.signs box36647_3_gram152_run0 0 0 5 6 (170209619367749) true = box36647_3_gram152_right := by decide +kernel

def box36647_3_gram282_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_3_gram0_right.bind (run row36647Orientation.signs 2 0xa4515041))).map Grid.toRows)
def box36647_3_gram282_run0 : Option (Grid 11) := box36647_3_gram282_run0Rows.map Grid.ofRows
theorem box36647_3_gram282_run0_eq : (box36647_3_gram0_right.bind (run row36647Orientation.signs 2 0xa4515041)) = box36647_3_gram282_run0 := by decide +kernel

theorem box36647_3_gram282_run : box36647_3_gram0_right.bind (run row36647Orientation.signs 2 0xa4515041) = box36647_3_gram282_run0 :=
  box36647_3_gram282_run0_eq

def box36647_3_gram282_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_3_gram282_run0 0 0 4 6 (-93026894887999) false).map Grid.toRows)
def box36647_3_gram282_left : Option (Grid 11) := box36647_3_gram282_leftRows.map Grid.ofRows
theorem box36647_3_gram282_left_eq : splitChild? row36647Orientation.signs box36647_3_gram282_run0 0 0 4 6 (-93026894887999) false = box36647_3_gram282_left := by decide +kernel

def box36647_3_gram282_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_3_gram282_run0 0 0 4 6 (-93026894887999) true).map Grid.toRows)
def box36647_3_gram282_right : Option (Grid 11) := box36647_3_gram282_rightRows.map Grid.ofRows
theorem box36647_3_gram282_right_eq : splitChild? row36647Orientation.signs box36647_3_gram282_run0 0 0 4 6 (-93026894887999) true = box36647_3_gram282_right := by decide +kernel

theorem box36647_3_gram283_run : box36647_3_gram282_left.bind (run row36647Orientation.signs 0 0x0) = box36647_3_gram282_left :=
  run_from_zero row36647Orientation.signs 0 box36647_3_gram282_left

def box36647_3_gram283_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_3_gram282_left 0 0 5 6 (93026894887998) false).map Grid.toRows)
def box36647_3_gram283_left : Option (Grid 11) := box36647_3_gram283_leftRows.map Grid.ofRows
theorem box36647_3_gram283_left_eq : splitChild? row36647Orientation.signs box36647_3_gram282_left 0 0 5 6 (93026894887998) false = box36647_3_gram283_left := by decide +kernel

def box36647_3_gram283_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_3_gram282_left 0 0 5 6 (93026894887998) true).map Grid.toRows)
def box36647_3_gram283_right : Option (Grid 11) := box36647_3_gram283_rightRows.map Grid.ofRows
theorem box36647_3_gram283_right_eq : splitChild? row36647Orientation.signs box36647_3_gram282_left 0 0 5 6 (93026894887998) true = box36647_3_gram283_right := by decide +kernel

theorem box36647_3_gram284_run : box36647_3_gram283_left.bind (run row36647Orientation.signs 0 0x0) = box36647_3_gram283_left :=
  run_from_zero row36647Orientation.signs 0 box36647_3_gram283_left

def box36647_3_gram284_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_3_gram283_left 0 0 4 5 (144482044541165) false).map Grid.toRows)
def box36647_3_gram284_left : Option (Grid 11) := box36647_3_gram284_leftRows.map Grid.ofRows
theorem box36647_3_gram284_left_eq : splitChild? row36647Orientation.signs box36647_3_gram283_left 0 0 4 5 (144482044541165) false = box36647_3_gram284_left := by decide +kernel

def box36647_3_gram284_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_3_gram283_left 0 0 4 5 (144482044541165) true).map Grid.toRows)
def box36647_3_gram284_right : Option (Grid 11) := box36647_3_gram284_rightRows.map Grid.ofRows
theorem box36647_3_gram284_right_eq : splitChild? row36647Orientation.signs box36647_3_gram283_left 0 0 4 5 (144482044541165) true = box36647_3_gram284_right := by decide +kernel

theorem box36647_3_gram353_run : box36647_3_gram283_right.bind (run row36647Orientation.signs 0 0x0) = box36647_3_gram283_right :=
  run_from_zero row36647Orientation.signs 0 box36647_3_gram283_right

def box36647_3_gram353_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_3_gram283_right 0 0 4 5 (144482044541165) false).map Grid.toRows)
def box36647_3_gram353_left : Option (Grid 11) := box36647_3_gram353_leftRows.map Grid.ofRows
theorem box36647_3_gram353_left_eq : splitChild? row36647Orientation.signs box36647_3_gram283_right 0 0 4 5 (144482044541165) false = box36647_3_gram353_left := by decide +kernel

def box36647_3_gram353_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_3_gram283_right 0 0 4 5 (144482044541165) true).map Grid.toRows)
def box36647_3_gram353_right : Option (Grid 11) := box36647_3_gram353_rightRows.map Grid.ofRows
theorem box36647_3_gram353_right_eq : splitChild? row36647Orientation.signs box36647_3_gram283_right 0 0 4 5 (144482044541165) true = box36647_3_gram353_right := by decide +kernel

theorem box36647_3_gram354_run : box36647_3_gram353_left.bind (run row36647Orientation.signs 0 0x0) = box36647_3_gram353_left :=
  run_from_zero row36647Orientation.signs 0 box36647_3_gram353_left

def box36647_3_gram354_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_3_gram353_left 0 0 5 6 (144482044541165) false).map Grid.toRows)
def box36647_3_gram354_left : Option (Grid 11) := box36647_3_gram354_leftRows.map Grid.ofRows
theorem box36647_3_gram354_left_eq : splitChild? row36647Orientation.signs box36647_3_gram353_left 0 0 5 6 (144482044541165) false = box36647_3_gram354_left := by decide +kernel

def box36647_3_gram354_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_3_gram353_left 0 0 5 6 (144482044541165) true).map Grid.toRows)
def box36647_3_gram354_right : Option (Grid 11) := box36647_3_gram354_rightRows.map Grid.ofRows
theorem box36647_3_gram354_right_eq : splitChild? row36647Orientation.signs box36647_3_gram353_left 0 0 5 6 (144482044541165) true = box36647_3_gram354_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order11StressFaces
