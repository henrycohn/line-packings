module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30493Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30493Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 30493 on coherence interval 5

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box30493_5_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row30493Pattern row30493Cuts (205635062673177, 206004498580110)))).map Grid.toRows)
def box30493_5_start : Option (Grid 12) := box30493_5_startRows.map Grid.ofRows
theorem box30493_5_start_eq : (some (angleStart row30493Pattern row30493Cuts (205635062673177, 206004498580110))) = box30493_5_start := by decide +kernel

def box30493_5_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_5_start.bind (run row30493Orientation.signs 2 0xb1655061))).map Grid.toRows)
def box30493_5_gram0_run0 : Option (Grid 12) := box30493_5_gram0_run0Rows.map Grid.ofRows
theorem box30493_5_gram0_run0_eq : (box30493_5_start.bind (run row30493Orientation.signs 2 0xb1655061)) = box30493_5_gram0_run0 := by decide +kernel

theorem box30493_5_gram0_run : box30493_5_start.bind (run row30493Orientation.signs 2 0xb1655061) = box30493_5_gram0_run0 :=
  box30493_5_gram0_run0_eq

def box30493_5_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_5_gram0_run0 0 0 2 3 (112494026408898) false).map Grid.toRows)
def box30493_5_gram0_left : Option (Grid 12) := box30493_5_gram0_leftRows.map Grid.ofRows
theorem box30493_5_gram0_left_eq : splitChild? row30493Orientation.signs box30493_5_gram0_run0 0 0 2 3 (112494026408898) false = box30493_5_gram0_left := by decide +kernel

def box30493_5_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_5_gram0_run0 0 0 2 3 (112494026408898) true).map Grid.toRows)
def box30493_5_gram0_right : Option (Grid 12) := box30493_5_gram0_rightRows.map Grid.ofRows
theorem box30493_5_gram0_right_eq : splitChild? row30493Orientation.signs box30493_5_gram0_run0 0 0 2 3 (112494026408898) true = box30493_5_gram0_right := by decide +kernel

theorem box30493_5_gram1_run : box30493_5_gram0_left.bind (run row30493Orientation.signs 0 0x0) = box30493_5_gram0_left :=
  run_from_zero row30493Orientation.signs 0 box30493_5_gram0_left

def box30493_5_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_5_gram0_left 0 0 3 5 (-112494026408898) false).map Grid.toRows)
def box30493_5_gram1_left : Option (Grid 12) := box30493_5_gram1_leftRows.map Grid.ofRows
theorem box30493_5_gram1_left_eq : splitChild? row30493Orientation.signs box30493_5_gram0_left 0 0 3 5 (-112494026408898) false = box30493_5_gram1_left := by decide +kernel

def box30493_5_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_5_gram0_left 0 0 3 5 (-112494026408898) true).map Grid.toRows)
def box30493_5_gram1_right : Option (Grid 12) := box30493_5_gram1_rightRows.map Grid.ofRows
theorem box30493_5_gram1_right_eq : splitChild? row30493Orientation.signs box30493_5_gram0_left 0 0 3 5 (-112494026408898) true = box30493_5_gram1_right := by decide +kernel

theorem box30493_5_gram27_run : box30493_5_gram1_right.bind (run row30493Orientation.signs 0 0x0) = box30493_5_gram1_right :=
  run_from_zero row30493Orientation.signs 0 box30493_5_gram1_right

def box30493_5_gram27_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_5_gram1_right 0 0 2 3 (65738790323292) false).map Grid.toRows)
def box30493_5_gram27_left : Option (Grid 12) := box30493_5_gram27_leftRows.map Grid.ofRows
theorem box30493_5_gram27_left_eq : splitChild? row30493Orientation.signs box30493_5_gram1_right 0 0 2 3 (65738790323292) false = box30493_5_gram27_left := by decide +kernel

def box30493_5_gram27_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_5_gram1_right 0 0 2 3 (65738790323292) true).map Grid.toRows)
def box30493_5_gram27_right : Option (Grid 12) := box30493_5_gram27_rightRows.map Grid.ofRows
theorem box30493_5_gram27_right_eq : splitChild? row30493Orientation.signs box30493_5_gram1_right 0 0 2 3 (65738790323292) true = box30493_5_gram27_right := by decide +kernel

theorem box30493_5_gram37_run : box30493_5_gram27_right.bind (run row30493Orientation.signs 0 0x0) = box30493_5_gram27_right :=
  run_from_zero row30493Orientation.signs 0 box30493_5_gram27_right

def box30493_5_gram37_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_5_gram27_right 0 0 3 5 (-65738790323292) false).map Grid.toRows)
def box30493_5_gram37_left : Option (Grid 12) := box30493_5_gram37_leftRows.map Grid.ofRows
theorem box30493_5_gram37_left_eq : splitChild? row30493Orientation.signs box30493_5_gram27_right 0 0 3 5 (-65738790323292) false = box30493_5_gram37_left := by decide +kernel

def box30493_5_gram37_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_5_gram27_right 0 0 3 5 (-65738790323292) true).map Grid.toRows)
def box30493_5_gram37_right : Option (Grid 12) := box30493_5_gram37_rightRows.map Grid.ofRows
theorem box30493_5_gram37_right_eq : splitChild? row30493Orientation.signs box30493_5_gram27_right 0 0 3 5 (-65738790323292) true = box30493_5_gram37_right := by decide +kernel

def box30493_5_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_5_gram37_left.bind (run row30493Orientation.signs 1 0x2153))).map Grid.toRows)
def box30493_5_gram38_run0 : Option (Grid 12) := box30493_5_gram38_run0Rows.map Grid.ofRows
theorem box30493_5_gram38_run0_eq : (box30493_5_gram37_left.bind (run row30493Orientation.signs 1 0x2153)) = box30493_5_gram38_run0 := by decide +kernel

theorem box30493_5_gram38_run : box30493_5_gram37_left.bind (run row30493Orientation.signs 1 0x2153) = box30493_5_gram38_run0 :=
  box30493_5_gram38_run0_eq

def box30493_5_gram38_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_5_gram38_run0 0 0 2 3 (89116408366095) false).map Grid.toRows)
def box30493_5_gram38_left : Option (Grid 12) := box30493_5_gram38_leftRows.map Grid.ofRows
theorem box30493_5_gram38_left_eq : splitChild? row30493Orientation.signs box30493_5_gram38_run0 0 0 2 3 (89116408366095) false = box30493_5_gram38_left := by decide +kernel

def box30493_5_gram38_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_5_gram38_run0 0 0 2 3 (89116408366095) true).map Grid.toRows)
def box30493_5_gram38_right : Option (Grid 12) := box30493_5_gram38_rightRows.map Grid.ofRows
theorem box30493_5_gram38_right_eq : splitChild? row30493Orientation.signs box30493_5_gram38_run0 0 0 2 3 (89116408366095) true = box30493_5_gram38_right := by decide +kernel

def box30493_5_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_5_gram38_left.bind (run row30493Orientation.signs 2 0x87929832))).map Grid.toRows)
def box30493_5_gram39_run0 : Option (Grid 12) := box30493_5_gram39_run0Rows.map Grid.ofRows
theorem box30493_5_gram39_run0_eq : (box30493_5_gram38_left.bind (run row30493Orientation.signs 2 0x87929832)) = box30493_5_gram39_run0 := by decide +kernel

theorem box30493_5_gram39_run : box30493_5_gram38_left.bind (run row30493Orientation.signs 2 0x87929832) = box30493_5_gram39_run0 :=
  box30493_5_gram39_run0_eq

def box30493_5_gram39_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_5_gram39_run0 0 0 3 5 (-89116408366095) false).map Grid.toRows)
def box30493_5_gram39_left : Option (Grid 12) := box30493_5_gram39_leftRows.map Grid.ofRows
theorem box30493_5_gram39_left_eq : splitChild? row30493Orientation.signs box30493_5_gram39_run0 0 0 3 5 (-89116408366095) false = box30493_5_gram39_left := by decide +kernel

def box30493_5_gram39_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_5_gram39_run0 0 0 3 5 (-89116408366095) true).map Grid.toRows)
def box30493_5_gram39_right : Option (Grid 12) := box30493_5_gram39_rightRows.map Grid.ofRows
theorem box30493_5_gram39_right_eq : splitChild? row30493Orientation.signs box30493_5_gram39_run0 0 0 3 5 (-89116408366095) true = box30493_5_gram39_right := by decide +kernel

def box30493_5_gram70_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_5_gram38_right.bind (run row30493Orientation.signs 2 0xb3613120))).map Grid.toRows)
def box30493_5_gram70_run0 : Option (Grid 12) := box30493_5_gram70_run0Rows.map Grid.ofRows
theorem box30493_5_gram70_run0_eq : (box30493_5_gram38_right.bind (run row30493Orientation.signs 2 0xb3613120)) = box30493_5_gram70_run0 := by decide +kernel

theorem box30493_5_gram70_run : box30493_5_gram38_right.bind (run row30493Orientation.signs 2 0xb3613120) = box30493_5_gram70_run0 :=
  box30493_5_gram70_run0_eq

def box30493_5_gram70_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_5_gram70_run0 0 0 3 5 (-89116408366095) false).map Grid.toRows)
def box30493_5_gram70_left : Option (Grid 12) := box30493_5_gram70_leftRows.map Grid.ofRows
theorem box30493_5_gram70_left_eq : splitChild? row30493Orientation.signs box30493_5_gram70_run0 0 0 3 5 (-89116408366095) false = box30493_5_gram70_left := by decide +kernel

def box30493_5_gram70_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_5_gram70_run0 0 0 3 5 (-89116408366095) true).map Grid.toRows)
def box30493_5_gram70_right : Option (Grid 12) := box30493_5_gram70_rightRows.map Grid.ofRows
theorem box30493_5_gram70_right_eq : splitChild? row30493Orientation.signs box30493_5_gram70_run0 0 0 3 5 (-89116408366095) true = box30493_5_gram70_right := by decide +kernel

def box30493_5_gram97_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_5_gram37_right.bind (run row30493Orientation.signs 1 0xb375))).map Grid.toRows)
def box30493_5_gram97_run0 : Option (Grid 12) := box30493_5_gram97_run0Rows.map Grid.ofRows
theorem box30493_5_gram97_run0_eq : (box30493_5_gram37_right.bind (run row30493Orientation.signs 1 0xb375)) = box30493_5_gram97_run0 := by decide +kernel

theorem box30493_5_gram97_run : box30493_5_gram37_right.bind (run row30493Orientation.signs 1 0xb375) = box30493_5_gram97_run0 :=
  box30493_5_gram97_run0_eq

def box30493_5_gram97_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_5_gram97_run0 0 0 2 3 (89116408366095) false).map Grid.toRows)
def box30493_5_gram97_left : Option (Grid 12) := box30493_5_gram97_leftRows.map Grid.ofRows
theorem box30493_5_gram97_left_eq : splitChild? row30493Orientation.signs box30493_5_gram97_run0 0 0 2 3 (89116408366095) false = box30493_5_gram97_left := by decide +kernel

def box30493_5_gram97_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_5_gram97_run0 0 0 2 3 (89116408366095) true).map Grid.toRows)
def box30493_5_gram97_right : Option (Grid 12) := box30493_5_gram97_rightRows.map Grid.ofRows
theorem box30493_5_gram97_right_eq : splitChild? row30493Orientation.signs box30493_5_gram97_run0 0 0 2 3 (89116408366095) true = box30493_5_gram97_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order12StressFaces
