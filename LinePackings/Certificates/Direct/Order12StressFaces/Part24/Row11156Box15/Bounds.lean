module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part24.Row11156Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part24.Row11156Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 11156 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box11156_15_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row11156Pattern row11156Cuts (209329421742506, 209698857649439)))).map Grid.toRows)
def box11156_15_start : Option (Grid 12) := box11156_15_startRows.map Grid.ofRows
theorem box11156_15_start_eq : (some (angleStart row11156Pattern row11156Cuts (209329421742506, 209698857649439))) = box11156_15_start := by decide +kernel

def box11156_15_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11156_15_start.bind (run row11156Orientation.signs 4 0xa1425142a0427261))).map Grid.toRows)
def box11156_15_gram0_run0 : Option (Grid 12) := box11156_15_gram0_run0Rows.map Grid.ofRows
theorem box11156_15_gram0_run0_eq : (box11156_15_start.bind (run row11156Orientation.signs 4 0xa1425142a0427261)) = box11156_15_gram0_run0 := by decide +kernel

theorem box11156_15_gram0_run : box11156_15_start.bind (run row11156Orientation.signs 4 0xa1425142a0427261) = box11156_15_gram0_run0 :=
  box11156_15_gram0_run0_eq

def box11156_15_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11156Orientation.signs box11156_15_gram0_run0 0 0 3 6 (111841699595311) false).map Grid.toRows)
def box11156_15_gram0_left : Option (Grid 12) := box11156_15_gram0_leftRows.map Grid.ofRows
theorem box11156_15_gram0_left_eq : splitChild? row11156Orientation.signs box11156_15_gram0_run0 0 0 3 6 (111841699595311) false = box11156_15_gram0_left := by decide +kernel

def box11156_15_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11156Orientation.signs box11156_15_gram0_run0 0 0 3 6 (111841699595311) true).map Grid.toRows)
def box11156_15_gram0_right : Option (Grid 12) := box11156_15_gram0_rightRows.map Grid.ofRows
theorem box11156_15_gram0_right_eq : splitChild? row11156Orientation.signs box11156_15_gram0_run0 0 0 3 6 (111841699595311) true = box11156_15_gram0_right := by decide +kernel

theorem box11156_15_gram1_run : box11156_15_gram0_left.bind (run row11156Orientation.signs 0 0x0) = box11156_15_gram0_left :=
  run_from_zero row11156Orientation.signs 0 box11156_15_gram0_left

def box11156_15_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11156Orientation.signs box11156_15_gram0_left 0 0 3 4 (106033937051302) false).map Grid.toRows)
def box11156_15_gram1_left : Option (Grid 12) := box11156_15_gram1_leftRows.map Grid.ofRows
theorem box11156_15_gram1_left_eq : splitChild? row11156Orientation.signs box11156_15_gram0_left 0 0 3 4 (106033937051302) false = box11156_15_gram1_left := by decide +kernel

def box11156_15_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11156Orientation.signs box11156_15_gram0_left 0 0 3 4 (106033937051302) true).map Grid.toRows)
def box11156_15_gram1_right : Option (Grid 12) := box11156_15_gram1_rightRows.map Grid.ofRows
theorem box11156_15_gram1_right_eq : splitChild? row11156Orientation.signs box11156_15_gram0_left 0 0 3 4 (106033937051302) true = box11156_15_gram1_right := by decide +kernel

def box11156_15_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11156_15_gram1_left.bind (run row11156Orientation.signs 1 0x3210))).map Grid.toRows)
def box11156_15_gram2_run0 : Option (Grid 12) := box11156_15_gram2_run0Rows.map Grid.ofRows
theorem box11156_15_gram2_run0_eq : (box11156_15_gram1_left.bind (run row11156Orientation.signs 1 0x3210)) = box11156_15_gram2_run0 := by decide +kernel

theorem box11156_15_gram2_run : box11156_15_gram1_left.bind (run row11156Orientation.signs 1 0x3210) = box11156_15_gram2_run0 :=
  box11156_15_gram2_run0_eq

def box11156_15_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11156Orientation.signs box11156_15_gram2_run0 0 0 3 6 (70859035774456) false).map Grid.toRows)
def box11156_15_gram2_left : Option (Grid 12) := box11156_15_gram2_leftRows.map Grid.ofRows
theorem box11156_15_gram2_left_eq : splitChild? row11156Orientation.signs box11156_15_gram2_run0 0 0 3 6 (70859035774456) false = box11156_15_gram2_left := by decide +kernel

def box11156_15_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11156Orientation.signs box11156_15_gram2_run0 0 0 3 6 (70859035774456) true).map Grid.toRows)
def box11156_15_gram2_right : Option (Grid 12) := box11156_15_gram2_rightRows.map Grid.ofRows
theorem box11156_15_gram2_right_eq : splitChild? row11156Orientation.signs box11156_15_gram2_run0 0 0 3 6 (70859035774456) true = box11156_15_gram2_right := by decide +kernel

theorem box11156_15_gram3_run : box11156_15_gram2_left.bind (run row11156Orientation.signs 0 0x0) = box11156_15_gram2_left :=
  run_from_zero row11156Orientation.signs 0 box11156_15_gram2_left

def box11156_15_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11156Orientation.signs box11156_15_gram2_left 0 0 3 4 (67955154502452) false).map Grid.toRows)
def box11156_15_gram3_left : Option (Grid 12) := box11156_15_gram3_leftRows.map Grid.ofRows
theorem box11156_15_gram3_left_eq : splitChild? row11156Orientation.signs box11156_15_gram2_left 0 0 3 4 (67955154502452) false = box11156_15_gram3_left := by decide +kernel

def box11156_15_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11156Orientation.signs box11156_15_gram2_left 0 0 3 4 (67955154502452) true).map Grid.toRows)
def box11156_15_gram3_right : Option (Grid 12) := box11156_15_gram3_rightRows.map Grid.ofRows
theorem box11156_15_gram3_right_eq : splitChild? row11156Orientation.signs box11156_15_gram2_left 0 0 3 4 (67955154502452) true = box11156_15_gram3_right := by decide +kernel

theorem box11156_15_gram36_run : box11156_15_gram2_right.bind (run row11156Orientation.signs 0 0x0) = box11156_15_gram2_right :=
  run_from_zero row11156Orientation.signs 0 box11156_15_gram2_right

def box11156_15_gram36_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11156Orientation.signs box11156_15_gram2_right 0 0 3 4 (67955154502452) false).map Grid.toRows)
def box11156_15_gram36_left : Option (Grid 12) := box11156_15_gram36_leftRows.map Grid.ofRows
theorem box11156_15_gram36_left_eq : splitChild? row11156Orientation.signs box11156_15_gram2_right 0 0 3 4 (67955154502452) false = box11156_15_gram36_left := by decide +kernel

def box11156_15_gram36_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11156Orientation.signs box11156_15_gram2_right 0 0 3 4 (67955154502452) true).map Grid.toRows)
def box11156_15_gram36_right : Option (Grid 12) := box11156_15_gram36_rightRows.map Grid.ofRows
theorem box11156_15_gram36_right_eq : splitChild? row11156Orientation.signs box11156_15_gram2_right 0 0 3 4 (67955154502452) true = box11156_15_gram36_right := by decide +kernel

theorem box11156_15_gram37_run : box11156_15_gram36_left.bind (run row11156Orientation.signs 0 0x0) = box11156_15_gram36_left :=
  run_from_zero row11156Orientation.signs 0 box11156_15_gram36_left

def box11156_15_gram37_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11156Orientation.signs box11156_15_gram36_left 0 0 3 6 (91350367684883) false).map Grid.toRows)
def box11156_15_gram37_left : Option (Grid 12) := box11156_15_gram37_leftRows.map Grid.ofRows
theorem box11156_15_gram37_left_eq : splitChild? row11156Orientation.signs box11156_15_gram36_left 0 0 3 6 (91350367684883) false = box11156_15_gram37_left := by decide +kernel

def box11156_15_gram37_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11156Orientation.signs box11156_15_gram36_left 0 0 3 6 (91350367684883) true).map Grid.toRows)
def box11156_15_gram37_right : Option (Grid 12) := box11156_15_gram37_rightRows.map Grid.ofRows
theorem box11156_15_gram37_right_eq : splitChild? row11156Orientation.signs box11156_15_gram36_left 0 0 3 6 (91350367684883) true = box11156_15_gram37_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order12StressFaces
