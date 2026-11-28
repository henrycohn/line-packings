module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part112.Row27034Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part112.Row27034Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 27034 on coherence interval 3

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box27034_3_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row27034Pattern row27034Cuts (204896190859312, 205265626766245)))).map Grid.toRows)
def box27034_3_start : Option (Grid 12) := box27034_3_startRows.map Grid.ofRows
theorem box27034_3_start_eq : (some (angleStart row27034Pattern row27034Cuts (204896190859312, 205265626766245))) = box27034_3_start := by decide +kernel

def box27034_3_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_3_start.bind (run row27034Orientation.signs 7 0x4210321021303210213032102130))).map Grid.toRows)
def box27034_3_gram0_run0 : Option (Grid 12) := box27034_3_gram0_run0Rows.map Grid.ofRows
theorem box27034_3_gram0_run0_eq : (box27034_3_start.bind (run row27034Orientation.signs 7 0x4210321021303210213032102130)) = box27034_3_gram0_run0 := by decide +kernel

theorem box27034_3_gram0_run : box27034_3_start.bind (run row27034Orientation.signs 7 0x4210321021303210213032102130) = box27034_3_gram0_run0 :=
  box27034_3_gram0_run0_eq

def box27034_3_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_3_gram0_run0 0 0 0 11 (14875691586997) false).map Grid.toRows)
def box27034_3_gram0_left : Option (Grid 12) := box27034_3_gram0_leftRows.map Grid.ofRows
theorem box27034_3_gram0_left_eq : splitChild? row27034Orientation.signs box27034_3_gram0_run0 0 0 0 11 (14875691586997) false = box27034_3_gram0_left := by decide +kernel

def box27034_3_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_3_gram0_run0 0 0 0 11 (14875691586997) true).map Grid.toRows)
def box27034_3_gram0_right : Option (Grid 12) := box27034_3_gram0_rightRows.map Grid.ofRows
theorem box27034_3_gram0_right_eq : splitChild? row27034Orientation.signs box27034_3_gram0_run0 0 0 0 11 (14875691586997) true = box27034_3_gram0_right := by decide +kernel

theorem box27034_3_gram1_run : box27034_3_gram0_left.bind (run row27034Orientation.signs 0 0x0) = box27034_3_gram0_left :=
  run_from_zero row27034Orientation.signs 0 box27034_3_gram0_left

def box27034_3_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_3_gram0_left 0 0 0 11 (-80319276002627) false).map Grid.toRows)
def box27034_3_gram1_left : Option (Grid 12) := box27034_3_gram1_leftRows.map Grid.ofRows
theorem box27034_3_gram1_left_eq : splitChild? row27034Orientation.signs box27034_3_gram0_left 0 0 0 11 (-80319276002627) false = box27034_3_gram1_left := by decide +kernel

def box27034_3_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_3_gram0_left 0 0 0 11 (-80319276002627) true).map Grid.toRows)
def box27034_3_gram1_right : Option (Grid 12) := box27034_3_gram1_rightRows.map Grid.ofRows
theorem box27034_3_gram1_right_eq : splitChild? row27034Orientation.signs box27034_3_gram0_left 0 0 0 11 (-80319276002627) true = box27034_3_gram1_right := by decide +kernel

theorem box27034_3_gram7_run : box27034_3_gram1_right.bind (run row27034Orientation.signs 0 0x0) = box27034_3_gram1_right :=
  run_from_zero row27034Orientation.signs 0 box27034_3_gram1_right

def box27034_3_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_3_gram1_right 0 0 4 6 (-111046945961444) false).map Grid.toRows)
def box27034_3_gram7_left : Option (Grid 12) := box27034_3_gram7_leftRows.map Grid.ofRows
theorem box27034_3_gram7_left_eq : splitChild? row27034Orientation.signs box27034_3_gram1_right 0 0 4 6 (-111046945961444) false = box27034_3_gram7_left := by decide +kernel

def box27034_3_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_3_gram1_right 0 0 4 6 (-111046945961444) true).map Grid.toRows)
def box27034_3_gram7_right : Option (Grid 12) := box27034_3_gram7_rightRows.map Grid.ofRows
theorem box27034_3_gram7_right_eq : splitChild? row27034Orientation.signs box27034_3_gram1_right 0 0 4 6 (-111046945961444) true = box27034_3_gram7_right := by decide +kernel

theorem box27034_3_gram102_run : box27034_3_gram0_right.bind (run row27034Orientation.signs 0 0x0) = box27034_3_gram0_right :=
  run_from_zero row27034Orientation.signs 0 box27034_3_gram0_right

def box27034_3_gram102_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_3_gram0_right 0 0 0 11 (110070659176621) false).map Grid.toRows)
def box27034_3_gram102_left : Option (Grid 12) := box27034_3_gram102_leftRows.map Grid.ofRows
theorem box27034_3_gram102_left_eq : splitChild? row27034Orientation.signs box27034_3_gram0_right 0 0 0 11 (110070659176621) false = box27034_3_gram102_left := by decide +kernel

def box27034_3_gram102_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_3_gram0_right 0 0 0 11 (110070659176621) true).map Grid.toRows)
def box27034_3_gram102_right : Option (Grid 12) := box27034_3_gram102_rightRows.map Grid.ofRows
theorem box27034_3_gram102_right_eq : splitChild? row27034Orientation.signs box27034_3_gram0_right 0 0 0 11 (110070659176621) true = box27034_3_gram102_right := by decide +kernel

theorem box27034_3_gram103_run : box27034_3_gram102_left.bind (run row27034Orientation.signs 0 0x0) = box27034_3_gram102_left :=
  run_from_zero row27034Orientation.signs 0 box27034_3_gram102_left

def box27034_3_gram103_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_3_gram102_left 0 0 0 6 (111046945961443) false).map Grid.toRows)
def box27034_3_gram103_left : Option (Grid 12) := box27034_3_gram103_leftRows.map Grid.ofRows
theorem box27034_3_gram103_left_eq : splitChild? row27034Orientation.signs box27034_3_gram102_left 0 0 0 6 (111046945961443) false = box27034_3_gram103_left := by decide +kernel

def box27034_3_gram103_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_3_gram102_left 0 0 0 6 (111046945961443) true).map Grid.toRows)
def box27034_3_gram103_right : Option (Grid 12) := box27034_3_gram103_rightRows.map Grid.ofRows
theorem box27034_3_gram103_right_eq : splitChild? row27034Orientation.signs box27034_3_gram102_left 0 0 0 6 (111046945961443) true = box27034_3_gram103_right := by decide +kernel

def box27034_3_gram195_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_3_gram103_right.bind (run row27034Orientation.signs 1 0x6120))).map Grid.toRows)
def box27034_3_gram195_run0 : Option (Grid 12) := box27034_3_gram195_run0Rows.map Grid.ofRows
theorem box27034_3_gram195_run0_eq : (box27034_3_gram103_right.bind (run row27034Orientation.signs 1 0x6120)) = box27034_3_gram195_run0 := by decide +kernel

theorem box27034_3_gram195_run : box27034_3_gram103_right.bind (run row27034Orientation.signs 1 0x6120) = box27034_3_gram195_run0 :=
  box27034_3_gram195_run0_eq

def box27034_3_gram195_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_3_gram195_run0 0 0 4 6 (-111046945961444) false).map Grid.toRows)
def box27034_3_gram195_left : Option (Grid 12) := box27034_3_gram195_leftRows.map Grid.ofRows
theorem box27034_3_gram195_left_eq : splitChild? row27034Orientation.signs box27034_3_gram195_run0 0 0 4 6 (-111046945961444) false = box27034_3_gram195_left := by decide +kernel

def box27034_3_gram195_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_3_gram195_run0 0 0 4 6 (-111046945961444) true).map Grid.toRows)
def box27034_3_gram195_right : Option (Grid 12) := box27034_3_gram195_rightRows.map Grid.ofRows
theorem box27034_3_gram195_right_eq : splitChild? row27034Orientation.signs box27034_3_gram195_run0 0 0 4 6 (-111046945961444) true = box27034_3_gram195_right := by decide +kernel

theorem box27034_3_gram318_run : box27034_3_gram102_right.bind (run row27034Orientation.signs 0 0x0) = box27034_3_gram102_right :=
  run_from_zero row27034Orientation.signs 0 box27034_3_gram102_right

def box27034_3_gram318_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_3_gram102_right 0 0 0 6 (111046945961443) false).map Grid.toRows)
def box27034_3_gram318_left : Option (Grid 12) := box27034_3_gram318_leftRows.map Grid.ofRows
theorem box27034_3_gram318_left_eq : splitChild? row27034Orientation.signs box27034_3_gram102_right 0 0 0 6 (111046945961443) false = box27034_3_gram318_left := by decide +kernel

def box27034_3_gram318_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_3_gram102_right 0 0 0 6 (111046945961443) true).map Grid.toRows)
def box27034_3_gram318_right : Option (Grid 12) := box27034_3_gram318_rightRows.map Grid.ofRows
theorem box27034_3_gram318_right_eq : splitChild? row27034Orientation.signs box27034_3_gram102_right 0 0 0 6 (111046945961443) true = box27034_3_gram318_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order12StressFaces
