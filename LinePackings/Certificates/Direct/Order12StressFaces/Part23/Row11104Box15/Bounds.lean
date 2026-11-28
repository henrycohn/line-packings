module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part23.Row11104Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part23.Row11104Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 11104 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box11104_15_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row11104Pattern row11104Cuts (209329421742506, 209698857649439)))).map Grid.toRows)
def box11104_15_start : Option (Grid 12) := box11104_15_startRows.map Grid.ofRows
theorem box11104_15_start_eq : (some (angleStart row11104Pattern row11104Cuts (209329421742506, 209698857649439))) = box11104_15_start := by decide +kernel

def box11104_15_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_15_start.bind (run row11104Orientation.signs 4 0xa7b95142a0427261))).map Grid.toRows)
def box11104_15_gram0_run0 : Option (Grid 12) := box11104_15_gram0_run0Rows.map Grid.ofRows
theorem box11104_15_gram0_run0_eq : (box11104_15_start.bind (run row11104Orientation.signs 4 0xa7b95142a0427261)) = box11104_15_gram0_run0 := by decide +kernel

theorem box11104_15_gram0_run : box11104_15_start.bind (run row11104Orientation.signs 4 0xa7b95142a0427261) = box11104_15_gram0_run0 :=
  box11104_15_gram0_run0_eq

def box11104_15_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11104Orientation.signs box11104_15_gram0_run0 0 0 3 6 (110871211789763) false).map Grid.toRows)
def box11104_15_gram0_left : Option (Grid 12) := box11104_15_gram0_leftRows.map Grid.ofRows
theorem box11104_15_gram0_left_eq : splitChild? row11104Orientation.signs box11104_15_gram0_run0 0 0 3 6 (110871211789763) false = box11104_15_gram0_left := by decide +kernel

def box11104_15_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11104Orientation.signs box11104_15_gram0_run0 0 0 3 6 (110871211789763) true).map Grid.toRows)
def box11104_15_gram0_right : Option (Grid 12) := box11104_15_gram0_rightRows.map Grid.ofRows
theorem box11104_15_gram0_right_eq : splitChild? row11104Orientation.signs box11104_15_gram0_run0 0 0 3 6 (110871211789763) true = box11104_15_gram0_right := by decide +kernel

theorem box11104_15_gram1_run : box11104_15_gram0_left.bind (run row11104Orientation.signs 0 0x0) = box11104_15_gram0_left :=
  run_from_zero row11104Orientation.signs 0 box11104_15_gram0_left

def box11104_15_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11104Orientation.signs box11104_15_gram0_left 0 0 3 4 (106033937051302) false).map Grid.toRows)
def box11104_15_gram1_left : Option (Grid 12) := box11104_15_gram1_leftRows.map Grid.ofRows
theorem box11104_15_gram1_left_eq : splitChild? row11104Orientation.signs box11104_15_gram0_left 0 0 3 4 (106033937051302) false = box11104_15_gram1_left := by decide +kernel

def box11104_15_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11104Orientation.signs box11104_15_gram0_left 0 0 3 4 (106033937051302) true).map Grid.toRows)
def box11104_15_gram1_right : Option (Grid 12) := box11104_15_gram1_rightRows.map Grid.ofRows
theorem box11104_15_gram1_right_eq : splitChild? row11104Orientation.signs box11104_15_gram0_left 0 0 3 4 (106033937051302) true = box11104_15_gram1_right := by decide +kernel

def box11104_15_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_15_gram1_left.bind (run row11104Orientation.signs 1 0x3210))).map Grid.toRows)
def box11104_15_gram2_run0 : Option (Grid 12) := box11104_15_gram2_run0Rows.map Grid.ofRows
theorem box11104_15_gram2_run0_eq : (box11104_15_gram1_left.bind (run row11104Orientation.signs 1 0x3210)) = box11104_15_gram2_run0 := by decide +kernel

theorem box11104_15_gram2_run : box11104_15_gram1_left.bind (run row11104Orientation.signs 1 0x3210) = box11104_15_gram2_run0 :=
  box11104_15_gram2_run0_eq

def box11104_15_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11104Orientation.signs box11104_15_gram2_run0 0 0 3 6 (70373791871682) false).map Grid.toRows)
def box11104_15_gram2_left : Option (Grid 12) := box11104_15_gram2_leftRows.map Grid.ofRows
theorem box11104_15_gram2_left_eq : splitChild? row11104Orientation.signs box11104_15_gram2_run0 0 0 3 6 (70373791871682) false = box11104_15_gram2_left := by decide +kernel

def box11104_15_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11104Orientation.signs box11104_15_gram2_run0 0 0 3 6 (70373791871682) true).map Grid.toRows)
def box11104_15_gram2_right : Option (Grid 12) := box11104_15_gram2_rightRows.map Grid.ofRows
theorem box11104_15_gram2_right_eq : splitChild? row11104Orientation.signs box11104_15_gram2_run0 0 0 3 6 (70373791871682) true = box11104_15_gram2_right := by decide +kernel

theorem box11104_15_gram3_run : box11104_15_gram2_left.bind (run row11104Orientation.signs 0 0x0) = box11104_15_gram2_left :=
  run_from_zero row11104Orientation.signs 0 box11104_15_gram2_left

def box11104_15_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11104Orientation.signs box11104_15_gram2_left 0 0 3 4 (67955154502452) false).map Grid.toRows)
def box11104_15_gram3_left : Option (Grid 12) := box11104_15_gram3_leftRows.map Grid.ofRows
theorem box11104_15_gram3_left_eq : splitChild? row11104Orientation.signs box11104_15_gram2_left 0 0 3 4 (67955154502452) false = box11104_15_gram3_left := by decide +kernel

def box11104_15_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11104Orientation.signs box11104_15_gram2_left 0 0 3 4 (67955154502452) true).map Grid.toRows)
def box11104_15_gram3_right : Option (Grid 12) := box11104_15_gram3_rightRows.map Grid.ofRows
theorem box11104_15_gram3_right_eq : splitChild? row11104Orientation.signs box11104_15_gram2_left 0 0 3 4 (67955154502452) true = box11104_15_gram3_right := by decide +kernel

theorem box11104_15_gram4_run : box11104_15_gram3_left.bind (run row11104Orientation.signs 0 0x0) = box11104_15_gram3_left :=
  run_from_zero row11104Orientation.signs 0 box11104_15_gram3_left

def box11104_15_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11104Orientation.signs box11104_15_gram3_left 0 0 3 6 (50125081912642) false).map Grid.toRows)
def box11104_15_gram4_left : Option (Grid 12) := box11104_15_gram4_leftRows.map Grid.ofRows
theorem box11104_15_gram4_left_eq : splitChild? row11104Orientation.signs box11104_15_gram3_left 0 0 3 6 (50125081912642) false = box11104_15_gram4_left := by decide +kernel

def box11104_15_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11104Orientation.signs box11104_15_gram3_left 0 0 3 6 (50125081912642) true).map Grid.toRows)
def box11104_15_gram4_right : Option (Grid 12) := box11104_15_gram4_rightRows.map Grid.ofRows
theorem box11104_15_gram4_right_eq : splitChild? row11104Orientation.signs box11104_15_gram3_left 0 0 3 6 (50125081912642) true = box11104_15_gram4_right := by decide +kernel

def box11104_15_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_15_gram3_right.bind (run row11104Orientation.signs 2 0x32404031))).map Grid.toRows)
def box11104_15_gram35_run0 : Option (Grid 12) := box11104_15_gram35_run0Rows.map Grid.ofRows
theorem box11104_15_gram35_run0_eq : (box11104_15_gram3_right.bind (run row11104Orientation.signs 2 0x32404031)) = box11104_15_gram35_run0 := by decide +kernel

theorem box11104_15_gram35_run : box11104_15_gram3_right.bind (run row11104Orientation.signs 2 0x32404031) = box11104_15_gram35_run0 :=
  box11104_15_gram35_run0_eq

def box11104_15_gram35_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11104Orientation.signs box11104_15_gram35_run0 0 0 3 6 (50125081912642) false).map Grid.toRows)
def box11104_15_gram35_left : Option (Grid 12) := box11104_15_gram35_leftRows.map Grid.ofRows
theorem box11104_15_gram35_left_eq : splitChild? row11104Orientation.signs box11104_15_gram35_run0 0 0 3 6 (50125081912642) false = box11104_15_gram35_left := by decide +kernel

def box11104_15_gram35_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11104Orientation.signs box11104_15_gram35_run0 0 0 3 6 (50125081912642) true).map Grid.toRows)
def box11104_15_gram35_right : Option (Grid 12) := box11104_15_gram35_rightRows.map Grid.ofRows
theorem box11104_15_gram35_right_eq : splitChild? row11104Orientation.signs box11104_15_gram35_run0 0 0 3 6 (50125081912642) true = box11104_15_gram35_right := by decide +kernel

def box11104_15_gram62_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_15_gram2_right.bind (run row11104Orientation.signs 1 0xb386))).map Grid.toRows)
def box11104_15_gram62_run0 : Option (Grid 12) := box11104_15_gram62_run0Rows.map Grid.ofRows
theorem box11104_15_gram62_run0_eq : (box11104_15_gram2_right.bind (run row11104Orientation.signs 1 0xb386)) = box11104_15_gram62_run0 := by decide +kernel

theorem box11104_15_gram62_run : box11104_15_gram2_right.bind (run row11104Orientation.signs 1 0xb386) = box11104_15_gram62_run0 :=
  box11104_15_gram62_run0_eq

def box11104_15_gram62_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11104Orientation.signs box11104_15_gram62_run0 0 0 3 4 (67955154502452) false).map Grid.toRows)
def box11104_15_gram62_left : Option (Grid 12) := box11104_15_gram62_leftRows.map Grid.ofRows
theorem box11104_15_gram62_left_eq : splitChild? row11104Orientation.signs box11104_15_gram62_run0 0 0 3 4 (67955154502452) false = box11104_15_gram62_left := by decide +kernel

def box11104_15_gram62_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11104Orientation.signs box11104_15_gram62_run0 0 0 3 4 (67955154502452) true).map Grid.toRows)
def box11104_15_gram62_right : Option (Grid 12) := box11104_15_gram62_rightRows.map Grid.ofRows
theorem box11104_15_gram62_right_eq : splitChild? row11104Orientation.signs box11104_15_gram62_run0 0 0 3 4 (67955154502452) true = box11104_15_gram62_right := by decide +kernel

theorem box11104_15_gram63_run : box11104_15_gram62_left.bind (run row11104Orientation.signs 0 0x0) = box11104_15_gram62_left :=
  run_from_zero row11104Orientation.signs 0 box11104_15_gram62_left

def box11104_15_gram63_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11104Orientation.signs box11104_15_gram62_left 0 0 3 6 (90622501830722) false).map Grid.toRows)
def box11104_15_gram63_left : Option (Grid 12) := box11104_15_gram63_leftRows.map Grid.ofRows
theorem box11104_15_gram63_left_eq : splitChild? row11104Orientation.signs box11104_15_gram62_left 0 0 3 6 (90622501830722) false = box11104_15_gram63_left := by decide +kernel

def box11104_15_gram63_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11104Orientation.signs box11104_15_gram62_left 0 0 3 6 (90622501830722) true).map Grid.toRows)
def box11104_15_gram63_right : Option (Grid 12) := box11104_15_gram63_rightRows.map Grid.ofRows
theorem box11104_15_gram63_right_eq : splitChild? row11104Orientation.signs box11104_15_gram62_left 0 0 3 6 (90622501830722) true = box11104_15_gram63_right := by decide +kernel

theorem box11104_15_gram64_run : box11104_15_gram63_left.bind (run row11104Orientation.signs 0 0x0) = box11104_15_gram63_left :=
  run_from_zero row11104Orientation.signs 0 box11104_15_gram63_left

def box11104_15_gram64_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11104Orientation.signs box11104_15_gram63_left 0 0 3 4 (48915763228027) false).map Grid.toRows)
def box11104_15_gram64_left : Option (Grid 12) := box11104_15_gram64_leftRows.map Grid.ofRows
theorem box11104_15_gram64_left_eq : splitChild? row11104Orientation.signs box11104_15_gram63_left 0 0 3 4 (48915763228027) false = box11104_15_gram64_left := by decide +kernel

def box11104_15_gram64_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11104Orientation.signs box11104_15_gram63_left 0 0 3 4 (48915763228027) true).map Grid.toRows)
def box11104_15_gram64_right : Option (Grid 12) := box11104_15_gram64_rightRows.map Grid.ofRows
theorem box11104_15_gram64_right_eq : splitChild? row11104Orientation.signs box11104_15_gram63_left 0 0 3 4 (48915763228027) true = box11104_15_gram64_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order12StressFaces
