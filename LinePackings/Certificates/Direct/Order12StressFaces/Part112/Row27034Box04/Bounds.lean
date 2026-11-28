module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part112.Row27034Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part112.Row27034Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 27034 on coherence interval 4

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box27034_4_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row27034Pattern row27034Cuts (205265626766245, 205635062673177)))).map Grid.toRows)
def box27034_4_start : Option (Grid 12) := box27034_4_startRows.map Grid.ofRows
theorem box27034_4_start_eq : (some (angleStart row27034Pattern row27034Cuts (205265626766245, 205635062673177))) = box27034_4_start := by decide +kernel

def box27034_4_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_4_start.bind (run row27034Orientation.signs 7 0x4210321021303210213032102130))).map Grid.toRows)
def box27034_4_gram0_run0 : Option (Grid 12) := box27034_4_gram0_run0Rows.map Grid.ofRows
theorem box27034_4_gram0_run0_eq : (box27034_4_start.bind (run row27034Orientation.signs 7 0x4210321021303210213032102130)) = box27034_4_gram0_run0 := by decide +kernel

theorem box27034_4_gram0_run : box27034_4_start.bind (run row27034Orientation.signs 7 0x4210321021303210213032102130) = box27034_4_gram0_run0 :=
  box27034_4_gram0_run0_eq

def box27034_4_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_4_gram0_run0 0 0 0 11 (15635546878044) false).map Grid.toRows)
def box27034_4_gram0_left : Option (Grid 12) := box27034_4_gram0_leftRows.map Grid.ofRows
theorem box27034_4_gram0_left_eq : splitChild? row27034Orientation.signs box27034_4_gram0_run0 0 0 0 11 (15635546878044) false = box27034_4_gram0_left := by decide +kernel

def box27034_4_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_4_gram0_run0 0 0 0 11 (15635546878044) true).map Grid.toRows)
def box27034_4_gram0_right : Option (Grid 12) := box27034_4_gram0_rightRows.map Grid.ofRows
theorem box27034_4_gram0_right_eq : splitChild? row27034Orientation.signs box27034_4_gram0_run0 0 0 0 11 (15635546878044) true = box27034_4_gram0_right := by decide +kernel

theorem box27034_4_gram1_run : box27034_4_gram0_left.bind (run row27034Orientation.signs 0 0x0) = box27034_4_gram0_left :=
  run_from_zero row27034Orientation.signs 0 box27034_4_gram0_left

def box27034_4_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_4_gram0_left 0 0 0 11 (-79364211019522) false).map Grid.toRows)
def box27034_4_gram1_left : Option (Grid 12) := box27034_4_gram1_leftRows.map Grid.ofRows
theorem box27034_4_gram1_left_eq : splitChild? row27034Orientation.signs box27034_4_gram0_left 0 0 0 11 (-79364211019522) false = box27034_4_gram1_left := by decide +kernel

def box27034_4_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_4_gram0_left 0 0 0 11 (-79364211019522) true).map Grid.toRows)
def box27034_4_gram1_right : Option (Grid 12) := box27034_4_gram1_rightRows.map Grid.ofRows
theorem box27034_4_gram1_right_eq : splitChild? row27034Orientation.signs box27034_4_gram0_left 0 0 0 11 (-79364211019522) true = box27034_4_gram1_right := by decide +kernel

theorem box27034_4_gram7_run : box27034_4_gram1_right.bind (run row27034Orientation.signs 0 0x0) = box27034_4_gram1_right :=
  run_from_zero row27034Orientation.signs 0 box27034_4_gram1_right

def box27034_4_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_4_gram1_right 0 0 4 6 (-111770001300544) false).map Grid.toRows)
def box27034_4_gram7_left : Option (Grid 12) := box27034_4_gram7_leftRows.map Grid.ofRows
theorem box27034_4_gram7_left_eq : splitChild? row27034Orientation.signs box27034_4_gram1_right 0 0 4 6 (-111770001300544) false = box27034_4_gram7_left := by decide +kernel

def box27034_4_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_4_gram1_right 0 0 4 6 (-111770001300544) true).map Grid.toRows)
def box27034_4_gram7_right : Option (Grid 12) := box27034_4_gram7_rightRows.map Grid.ofRows
theorem box27034_4_gram7_right_eq : splitChild? row27034Orientation.signs box27034_4_gram1_right 0 0 4 6 (-111770001300544) true = box27034_4_gram7_right := by decide +kernel

theorem box27034_4_gram108_run : box27034_4_gram0_right.bind (run row27034Orientation.signs 0 0x0) = box27034_4_gram0_right :=
  run_from_zero row27034Orientation.signs 0 box27034_4_gram0_right

def box27034_4_gram108_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_4_gram0_right 0 0 0 11 (110635304775610) false).map Grid.toRows)
def box27034_4_gram108_left : Option (Grid 12) := box27034_4_gram108_leftRows.map Grid.ofRows
theorem box27034_4_gram108_left_eq : splitChild? row27034Orientation.signs box27034_4_gram0_right 0 0 0 11 (110635304775610) false = box27034_4_gram108_left := by decide +kernel

def box27034_4_gram108_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_4_gram0_right 0 0 0 11 (110635304775610) true).map Grid.toRows)
def box27034_4_gram108_right : Option (Grid 12) := box27034_4_gram108_rightRows.map Grid.ofRows
theorem box27034_4_gram108_right_eq : splitChild? row27034Orientation.signs box27034_4_gram0_right 0 0 0 11 (110635304775610) true = box27034_4_gram108_right := by decide +kernel

theorem box27034_4_gram109_run : box27034_4_gram108_left.bind (run row27034Orientation.signs 0 0x0) = box27034_4_gram108_left :=
  run_from_zero row27034Orientation.signs 0 box27034_4_gram108_left

def box27034_4_gram109_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_4_gram108_left 0 0 0 6 (111770001300543) false).map Grid.toRows)
def box27034_4_gram109_left : Option (Grid 12) := box27034_4_gram109_leftRows.map Grid.ofRows
theorem box27034_4_gram109_left_eq : splitChild? row27034Orientation.signs box27034_4_gram108_left 0 0 0 6 (111770001300543) false = box27034_4_gram109_left := by decide +kernel

def box27034_4_gram109_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_4_gram108_left 0 0 0 6 (111770001300543) true).map Grid.toRows)
def box27034_4_gram109_right : Option (Grid 12) := box27034_4_gram109_rightRows.map Grid.ofRows
theorem box27034_4_gram109_right_eq : splitChild? row27034Orientation.signs box27034_4_gram108_left 0 0 0 6 (111770001300543) true = box27034_4_gram109_right := by decide +kernel

def box27034_4_gram199_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_4_gram109_right.bind (run row27034Orientation.signs 1 0x6120))).map Grid.toRows)
def box27034_4_gram199_run0 : Option (Grid 12) := box27034_4_gram199_run0Rows.map Grid.ofRows
theorem box27034_4_gram199_run0_eq : (box27034_4_gram109_right.bind (run row27034Orientation.signs 1 0x6120)) = box27034_4_gram199_run0 := by decide +kernel

theorem box27034_4_gram199_run : box27034_4_gram109_right.bind (run row27034Orientation.signs 1 0x6120) = box27034_4_gram199_run0 :=
  box27034_4_gram199_run0_eq

def box27034_4_gram199_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_4_gram199_run0 0 0 4 6 (-111770001300544) false).map Grid.toRows)
def box27034_4_gram199_left : Option (Grid 12) := box27034_4_gram199_leftRows.map Grid.ofRows
theorem box27034_4_gram199_left_eq : splitChild? row27034Orientation.signs box27034_4_gram199_run0 0 0 4 6 (-111770001300544) false = box27034_4_gram199_left := by decide +kernel

def box27034_4_gram199_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_4_gram199_run0 0 0 4 6 (-111770001300544) true).map Grid.toRows)
def box27034_4_gram199_right : Option (Grid 12) := box27034_4_gram199_rightRows.map Grid.ofRows
theorem box27034_4_gram199_right_eq : splitChild? row27034Orientation.signs box27034_4_gram199_run0 0 0 4 6 (-111770001300544) true = box27034_4_gram199_right := by decide +kernel

theorem box27034_4_gram326_run : box27034_4_gram108_right.bind (run row27034Orientation.signs 0 0x0) = box27034_4_gram108_right :=
  run_from_zero row27034Orientation.signs 0 box27034_4_gram108_right

def box27034_4_gram326_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_4_gram108_right 0 0 0 6 (111770001300543) false).map Grid.toRows)
def box27034_4_gram326_left : Option (Grid 12) := box27034_4_gram326_leftRows.map Grid.ofRows
theorem box27034_4_gram326_left_eq : splitChild? row27034Orientation.signs box27034_4_gram108_right 0 0 0 6 (111770001300543) false = box27034_4_gram326_left := by decide +kernel

def box27034_4_gram326_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_4_gram108_right 0 0 0 6 (111770001300543) true).map Grid.toRows)
def box27034_4_gram326_right : Option (Grid 12) := box27034_4_gram326_rightRows.map Grid.ofRows
theorem box27034_4_gram326_right_eq : splitChild? row27034Orientation.signs box27034_4_gram108_right 0 0 0 6 (111770001300543) true = box27034_4_gram326_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order12StressFaces
