module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part31.Row12286Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part31.Row12286Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 12286 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box12286_15_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row12286Pattern row12286Cuts (209329421742506, 209698857649439)))).map Grid.toRows)
def box12286_15_start : Option (Grid 12) := box12286_15_startRows.map Grid.ofRows
theorem box12286_15_start_eq : (some (angleStart row12286Pattern row12286Cuts (209329421742506, 209698857649439))) = box12286_15_start := by decide +kernel

def box12286_15_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12286_15_start.bind (run row12286Orientation.signs 2 0x74b9b397))).map Grid.toRows)
def box12286_15_gram0_run0 : Option (Grid 12) := box12286_15_gram0_run0Rows.map Grid.ofRows
theorem box12286_15_gram0_run0_eq : (box12286_15_start.bind (run row12286Orientation.signs 2 0x74b9b397)) = box12286_15_gram0_run0 := by decide +kernel

theorem box12286_15_gram0_run : box12286_15_start.bind (run row12286Orientation.signs 2 0x74b9b397) = box12286_15_gram0_run0 :=
  box12286_15_gram0_run0_eq

def box12286_15_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12286Orientation.signs box12286_15_gram0_run0 0 0 6 11 (-111668667659751) false).map Grid.toRows)
def box12286_15_gram0_left : Option (Grid 12) := box12286_15_gram0_leftRows.map Grid.ofRows
theorem box12286_15_gram0_left_eq : splitChild? row12286Orientation.signs box12286_15_gram0_run0 0 0 6 11 (-111668667659751) false = box12286_15_gram0_left := by decide +kernel

def box12286_15_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12286Orientation.signs box12286_15_gram0_run0 0 0 6 11 (-111668667659751) true).map Grid.toRows)
def box12286_15_gram0_right : Option (Grid 12) := box12286_15_gram0_rightRows.map Grid.ofRows
theorem box12286_15_gram0_right_eq : splitChild? row12286Orientation.signs box12286_15_gram0_run0 0 0 6 11 (-111668667659751) true = box12286_15_gram0_right := by decide +kernel

theorem box12286_15_gram12_run : box12286_15_gram0_right.bind (run row12286Orientation.signs 0 0x0) = box12286_15_gram0_right :=
  run_from_zero row12286Orientation.signs 0 box12286_15_gram0_right

def box12286_15_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12286Orientation.signs box12286_15_gram0_right 0 0 5 6 (129400946044848) false).map Grid.toRows)
def box12286_15_gram12_left : Option (Grid 12) := box12286_15_gram12_leftRows.map Grid.ofRows
theorem box12286_15_gram12_left_eq : splitChild? row12286Orientation.signs box12286_15_gram0_right 0 0 5 6 (129400946044848) false = box12286_15_gram12_left := by decide +kernel

def box12286_15_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12286Orientation.signs box12286_15_gram0_right 0 0 5 6 (129400946044848) true).map Grid.toRows)
def box12286_15_gram12_right : Option (Grid 12) := box12286_15_gram12_rightRows.map Grid.ofRows
theorem box12286_15_gram12_right_eq : splitChild? row12286Orientation.signs box12286_15_gram0_right 0 0 5 6 (129400946044848) true = box12286_15_gram12_right := by decide +kernel

theorem box12286_15_gram13_run : box12286_15_gram12_left.bind (run row12286Orientation.signs 0 0x0) = box12286_15_gram12_left :=
  run_from_zero row12286Orientation.signs 0 box12286_15_gram12_left

def box12286_15_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12286Orientation.signs box12286_15_gram12_left 0 0 6 11 (-70772519806677) false).map Grid.toRows)
def box12286_15_gram13_left : Option (Grid 12) := box12286_15_gram13_leftRows.map Grid.ofRows
theorem box12286_15_gram13_left_eq : splitChild? row12286Orientation.signs box12286_15_gram12_left 0 0 6 11 (-70772519806677) false = box12286_15_gram13_left := by decide +kernel

def box12286_15_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12286Orientation.signs box12286_15_gram12_left 0 0 6 11 (-70772519806677) true).map Grid.toRows)
def box12286_15_gram13_right : Option (Grid 12) := box12286_15_gram13_rightRows.map Grid.ofRows
theorem box12286_15_gram13_right_eq : splitChild? row12286Orientation.signs box12286_15_gram12_left 0 0 6 11 (-70772519806677) true = box12286_15_gram13_right := by decide +kernel

theorem box12286_15_gram14_run : box12286_15_gram13_left.bind (run row12286Orientation.signs 0 0x0) = box12286_15_gram13_left :=
  run_from_zero row12286Orientation.signs 0 box12286_15_gram13_left

def box12286_15_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12286Orientation.signs box12286_15_gram13_left 0 0 5 6 (93695463457501) false).map Grid.toRows)
def box12286_15_gram14_left : Option (Grid 12) := box12286_15_gram14_leftRows.map Grid.ofRows
theorem box12286_15_gram14_left_eq : splitChild? row12286Orientation.signs box12286_15_gram13_left 0 0 5 6 (93695463457501) false = box12286_15_gram14_left := by decide +kernel

def box12286_15_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12286Orientation.signs box12286_15_gram13_left 0 0 5 6 (93695463457501) true).map Grid.toRows)
def box12286_15_gram14_right : Option (Grid 12) := box12286_15_gram14_rightRows.map Grid.ofRows
theorem box12286_15_gram14_right_eq : splitChild? row12286Orientation.signs box12286_15_gram13_left 0 0 5 6 (93695463457501) true = box12286_15_gram14_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order12StressFaces
