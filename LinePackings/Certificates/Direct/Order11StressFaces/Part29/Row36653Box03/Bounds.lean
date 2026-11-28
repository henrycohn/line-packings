module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36653Data

public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36653Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 36653 on coherence interval 3

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box36653_3_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row36653Pattern row36653Cuts (195507329128337, 195937194194333)))).map Grid.toRows)
def box36653_3_start : Option (Grid 11) := box36653_3_startRows.map Grid.ofRows
theorem box36653_3_start_eq : (some (angleStart row36653Pattern row36653Cuts (195507329128337, 195937194194333))) = box36653_3_start := by decide +kernel

def box36653_3_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_3_start.bind (run row36653Orientation.signs 3 0x3260603254a1))).map Grid.toRows)
def box36653_3_gram0_run0 : Option (Grid 11) := box36653_3_gram0_run0Rows.map Grid.ofRows
theorem box36653_3_gram0_run0_eq : (box36653_3_start.bind (run row36653Orientation.signs 3 0x3260603254a1)) = box36653_3_gram0_run0 := by decide +kernel

theorem box36653_3_gram0_run : box36653_3_start.bind (run row36653Orientation.signs 3 0x3260603254a1) = box36653_3_gram0_run0 :=
  box36653_3_gram0_run0_eq

def box36653_3_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_3_gram0_run0 0 0 0 5 (93026894887998) false).map Grid.toRows)
def box36653_3_gram0_left : Option (Grid 11) := box36653_3_gram0_leftRows.map Grid.ofRows
theorem box36653_3_gram0_left_eq : splitChild? row36653Orientation.signs box36653_3_gram0_run0 0 0 0 5 (93026894887998) false = box36653_3_gram0_left := by decide +kernel

def box36653_3_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_3_gram0_run0 0 0 0 5 (93026894887998) true).map Grid.toRows)
def box36653_3_gram0_right : Option (Grid 11) := box36653_3_gram0_rightRows.map Grid.ofRows
theorem box36653_3_gram0_right_eq : splitChild? row36653Orientation.signs box36653_3_gram0_run0 0 0 0 5 (93026894887998) true = box36653_3_gram0_right := by decide +kernel

def box36653_3_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_3_gram0_left.bind (run row36653Orientation.signs 1 0x5320))).map Grid.toRows)
def box36653_3_gram1_run0 : Option (Grid 11) := box36653_3_gram1_run0Rows.map Grid.ofRows
theorem box36653_3_gram1_run0_eq : (box36653_3_gram0_left.bind (run row36653Orientation.signs 1 0x5320)) = box36653_3_gram1_run0 := by decide +kernel

theorem box36653_3_gram1_run : box36653_3_gram0_left.bind (run row36653Orientation.signs 1 0x5320) = box36653_3_gram1_run0 :=
  box36653_3_gram1_run0_eq

def box36653_3_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_3_gram1_run0 0 0 0 8 (93026894887998) false).map Grid.toRows)
def box36653_3_gram1_left : Option (Grid 11) := box36653_3_gram1_leftRows.map Grid.ofRows
theorem box36653_3_gram1_left_eq : splitChild? row36653Orientation.signs box36653_3_gram1_run0 0 0 0 8 (93026894887998) false = box36653_3_gram1_left := by decide +kernel

def box36653_3_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_3_gram1_run0 0 0 0 8 (93026894887998) true).map Grid.toRows)
def box36653_3_gram1_right : Option (Grid 11) := box36653_3_gram1_rightRows.map Grid.ofRows
theorem box36653_3_gram1_right_eq : splitChild? row36653Orientation.signs box36653_3_gram1_run0 0 0 0 8 (93026894887998) true = box36653_3_gram1_right := by decide +kernel

def box36653_3_gram108_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_3_gram0_right.bind (run row36653Orientation.signs 1 0x4051))).map Grid.toRows)
def box36653_3_gram108_run0 : Option (Grid 11) := box36653_3_gram108_run0Rows.map Grid.ofRows
theorem box36653_3_gram108_run0_eq : (box36653_3_gram0_right.bind (run row36653Orientation.signs 1 0x4051)) = box36653_3_gram108_run0 := by decide +kernel

theorem box36653_3_gram108_run : box36653_3_gram0_right.bind (run row36653Orientation.signs 1 0x4051) = box36653_3_gram108_run0 :=
  box36653_3_gram108_run0_eq

def box36653_3_gram108_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_3_gram108_run0 0 0 0 8 (93026894887998) false).map Grid.toRows)
def box36653_3_gram108_left : Option (Grid 11) := box36653_3_gram108_leftRows.map Grid.ofRows
theorem box36653_3_gram108_left_eq : splitChild? row36653Orientation.signs box36653_3_gram108_run0 0 0 0 8 (93026894887998) false = box36653_3_gram108_left := by decide +kernel

def box36653_3_gram108_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_3_gram108_run0 0 0 0 8 (93026894887998) true).map Grid.toRows)
def box36653_3_gram108_right : Option (Grid 11) := box36653_3_gram108_rightRows.map Grid.ofRows
theorem box36653_3_gram108_right_eq : splitChild? row36653Orientation.signs box36653_3_gram108_run0 0 0 0 8 (93026894887998) true = box36653_3_gram108_right := by decide +kernel

theorem box36653_3_gram109_run : box36653_3_gram108_left.bind (run row36653Orientation.signs 0 0x0) = box36653_3_gram108_left :=
  run_from_zero row36653Orientation.signs 0 box36653_3_gram108_left

def box36653_3_gram109_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_3_gram108_left 0 0 5 8 (-93026894887999) false).map Grid.toRows)
def box36653_3_gram109_left : Option (Grid 11) := box36653_3_gram109_leftRows.map Grid.ofRows
theorem box36653_3_gram109_left_eq : splitChild? row36653Orientation.signs box36653_3_gram108_left 0 0 5 8 (-93026894887999) false = box36653_3_gram109_left := by decide +kernel

def box36653_3_gram109_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_3_gram108_left 0 0 5 8 (-93026894887999) true).map Grid.toRows)
def box36653_3_gram109_right : Option (Grid 11) := box36653_3_gram109_rightRows.map Grid.ofRows
theorem box36653_3_gram109_right_eq : splitChild? row36653Orientation.signs box36653_3_gram108_left 0 0 5 8 (-93026894887999) true = box36653_3_gram109_right := by decide +kernel

theorem box36653_3_gram110_run : box36653_3_gram109_left.bind (run row36653Orientation.signs 0 0x0) = box36653_3_gram109_left :=
  run_from_zero row36653Orientation.signs 0 box36653_3_gram109_left

def box36653_3_gram110_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_3_gram109_left 0 0 0 5 (144482044541165) false).map Grid.toRows)
def box36653_3_gram110_left : Option (Grid 11) := box36653_3_gram110_leftRows.map Grid.ofRows
theorem box36653_3_gram110_left_eq : splitChild? row36653Orientation.signs box36653_3_gram109_left 0 0 0 5 (144482044541165) false = box36653_3_gram110_left := by decide +kernel

def box36653_3_gram110_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_3_gram109_left 0 0 0 5 (144482044541165) true).map Grid.toRows)
def box36653_3_gram110_right : Option (Grid 11) := box36653_3_gram110_rightRows.map Grid.ofRows
theorem box36653_3_gram110_right_eq : splitChild? row36653Orientation.signs box36653_3_gram109_left 0 0 0 5 (144482044541165) true = box36653_3_gram110_right := by decide +kernel

theorem box36653_3_gram234_run : box36653_3_gram108_right.bind (run row36653Orientation.signs 0 0x0) = box36653_3_gram108_right :=
  run_from_zero row36653Orientation.signs 0 box36653_3_gram108_right

def box36653_3_gram234_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_3_gram108_right 0 0 5 8 (-93026894887999) false).map Grid.toRows)
def box36653_3_gram234_left : Option (Grid 11) := box36653_3_gram234_leftRows.map Grid.ofRows
theorem box36653_3_gram234_left_eq : splitChild? row36653Orientation.signs box36653_3_gram108_right 0 0 5 8 (-93026894887999) false = box36653_3_gram234_left := by decide +kernel

def box36653_3_gram234_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_3_gram108_right 0 0 5 8 (-93026894887999) true).map Grid.toRows)
def box36653_3_gram234_right : Option (Grid 11) := box36653_3_gram234_rightRows.map Grid.ofRows
theorem box36653_3_gram234_right_eq : splitChild? row36653Orientation.signs box36653_3_gram108_right 0 0 5 8 (-93026894887999) true = box36653_3_gram234_right := by decide +kernel

theorem box36653_3_gram280_run : box36653_3_gram234_right.bind (run row36653Orientation.signs 0 0x0) = box36653_3_gram234_right :=
  run_from_zero row36653Orientation.signs 0 box36653_3_gram234_right

def box36653_3_gram280_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_3_gram234_right 0 0 0 5 (144482044541165) false).map Grid.toRows)
def box36653_3_gram280_left : Option (Grid 11) := box36653_3_gram280_leftRows.map Grid.ofRows
theorem box36653_3_gram280_left_eq : splitChild? row36653Orientation.signs box36653_3_gram234_right 0 0 0 5 (144482044541165) false = box36653_3_gram280_left := by decide +kernel

def box36653_3_gram280_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_3_gram234_right 0 0 0 5 (144482044541165) true).map Grid.toRows)
def box36653_3_gram280_right : Option (Grid 11) := box36653_3_gram280_rightRows.map Grid.ofRows
theorem box36653_3_gram280_right_eq : splitChild? row36653Orientation.signs box36653_3_gram234_right 0 0 0 5 (144482044541165) true = box36653_3_gram280_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order11StressFaces
