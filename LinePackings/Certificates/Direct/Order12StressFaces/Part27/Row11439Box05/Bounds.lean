module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part27.Row11439Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part27.Row11439Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 11439 on coherence interval 5

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box11439_5_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row11439Pattern row11439Cuts (205635062673177, 206004498580110)))).map Grid.toRows)
def box11439_5_start : Option (Grid 12) := box11439_5_startRows.map Grid.ofRows
theorem box11439_5_start_eq : (some (angleStart row11439Pattern row11439Cuts (205635062673177, 206004498580110))) = box11439_5_start := by decide +kernel

def box11439_5_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_5_start.bind (run row11439Orientation.signs 4 0x2130425363723270))).map Grid.toRows)
def box11439_5_gram0_run0 : Option (Grid 12) := box11439_5_gram0_run0Rows.map Grid.ofRows
theorem box11439_5_gram0_run0_eq : (box11439_5_start.bind (run row11439Orientation.signs 4 0x2130425363723270)) = box11439_5_gram0_run0 := by decide +kernel

theorem box11439_5_gram0_run : box11439_5_start.bind (run row11439Orientation.signs 4 0x2130425363723270) = box11439_5_gram0_run0 :=
  box11439_5_gram0_run0_eq

def box11439_5_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_5_gram0_run0 0 0 0 5 (112494026408898) false).map Grid.toRows)
def box11439_5_gram0_left : Option (Grid 12) := box11439_5_gram0_leftRows.map Grid.ofRows
theorem box11439_5_gram0_left_eq : splitChild? row11439Orientation.signs box11439_5_gram0_run0 0 0 0 5 (112494026408898) false = box11439_5_gram0_left := by decide +kernel

def box11439_5_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_5_gram0_run0 0 0 0 5 (112494026408898) true).map Grid.toRows)
def box11439_5_gram0_right : Option (Grid 12) := box11439_5_gram0_rightRows.map Grid.ofRows
theorem box11439_5_gram0_right_eq : splitChild? row11439Orientation.signs box11439_5_gram0_run0 0 0 0 5 (112494026408898) true = box11439_5_gram0_right := by decide +kernel

theorem box11439_5_gram1_run : box11439_5_gram0_left.bind (run row11439Orientation.signs 0 0x0) = box11439_5_gram0_left :=
  run_from_zero row11439Orientation.signs 0 box11439_5_gram0_left

def box11439_5_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_5_gram0_left 0 0 3 10 (-112494026408898) false).map Grid.toRows)
def box11439_5_gram1_left : Option (Grid 12) := box11439_5_gram1_leftRows.map Grid.ofRows
theorem box11439_5_gram1_left_eq : splitChild? row11439Orientation.signs box11439_5_gram0_left 0 0 3 10 (-112494026408898) false = box11439_5_gram1_left := by decide +kernel

def box11439_5_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_5_gram0_left 0 0 3 10 (-112494026408898) true).map Grid.toRows)
def box11439_5_gram1_right : Option (Grid 12) := box11439_5_gram1_rightRows.map Grid.ofRows
theorem box11439_5_gram1_right_eq : splitChild? row11439Orientation.signs box11439_5_gram0_left 0 0 3 10 (-112494026408898) true = box11439_5_gram1_right := by decide +kernel

theorem box11439_5_gram2_run : box11439_5_gram1_left.bind (run row11439Orientation.signs 0 0x0) = box11439_5_gram1_left :=
  run_from_zero row11439Orientation.signs 0 box11439_5_gram1_left

def box11439_5_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_5_gram1_left 0 0 3 5 (-103536750626720) false).map Grid.toRows)
def box11439_5_gram2_left : Option (Grid 12) := box11439_5_gram2_leftRows.map Grid.ofRows
theorem box11439_5_gram2_left_eq : splitChild? row11439Orientation.signs box11439_5_gram1_left 0 0 3 5 (-103536750626720) false = box11439_5_gram2_left := by decide +kernel

def box11439_5_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_5_gram1_left 0 0 3 5 (-103536750626720) true).map Grid.toRows)
def box11439_5_gram2_right : Option (Grid 12) := box11439_5_gram2_rightRows.map Grid.ofRows
theorem box11439_5_gram2_right_eq : splitChild? row11439Orientation.signs box11439_5_gram1_left 0 0 3 5 (-103536750626720) true = box11439_5_gram2_right := by decide +kernel

theorem box11439_5_gram12_run : box11439_5_gram2_right.bind (run row11439Orientation.signs 0 0x0) = box11439_5_gram2_right :=
  run_from_zero row11439Orientation.signs 0 box11439_5_gram2_right

def box11439_5_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_5_gram2_right 0 0 0 5 (65738790323292) false).map Grid.toRows)
def box11439_5_gram12_left : Option (Grid 12) := box11439_5_gram12_leftRows.map Grid.ofRows
theorem box11439_5_gram12_left_eq : splitChild? row11439Orientation.signs box11439_5_gram2_right 0 0 0 5 (65738790323292) false = box11439_5_gram12_left := by decide +kernel

def box11439_5_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_5_gram2_right 0 0 0 5 (65738790323292) true).map Grid.toRows)
def box11439_5_gram12_right : Option (Grid 12) := box11439_5_gram12_rightRows.map Grid.ofRows
theorem box11439_5_gram12_right_eq : splitChild? row11439Orientation.signs box11439_5_gram2_right 0 0 0 5 (65738790323292) true = box11439_5_gram12_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order12StressFaces
