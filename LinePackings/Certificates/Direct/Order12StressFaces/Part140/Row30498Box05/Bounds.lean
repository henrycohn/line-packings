module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30498Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30498Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 30498 on coherence interval 5

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box30498_5_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row30498Pattern row30498Cuts (205635062673177, 206004498580110)))).map Grid.toRows)
def box30498_5_start : Option (Grid 12) := box30498_5_startRows.map Grid.ofRows
theorem box30498_5_start_eq : (some (angleStart row30498Pattern row30498Cuts (205635062673177, 206004498580110))) = box30498_5_start := by decide +kernel

def box30498_5_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_5_start.bind (run row30498Orientation.signs 3 0x549795746082))).map Grid.toRows)
def box30498_5_gram0_run0 : Option (Grid 12) := box30498_5_gram0_run0Rows.map Grid.ofRows
theorem box30498_5_gram0_run0_eq : (box30498_5_start.bind (run row30498Orientation.signs 3 0x549795746082)) = box30498_5_gram0_run0 := by decide +kernel

theorem box30498_5_gram0_run : box30498_5_start.bind (run row30498Orientation.signs 3 0x549795746082) = box30498_5_gram0_run0 :=
  box30498_5_gram0_run0_eq

def box30498_5_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_5_gram0_run0 0 0 2 10 (-112494026408898) false).map Grid.toRows)
def box30498_5_gram0_left : Option (Grid 12) := box30498_5_gram0_leftRows.map Grid.ofRows
theorem box30498_5_gram0_left_eq : splitChild? row30498Orientation.signs box30498_5_gram0_run0 0 0 2 10 (-112494026408898) false = box30498_5_gram0_left := by decide +kernel

def box30498_5_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_5_gram0_run0 0 0 2 10 (-112494026408898) true).map Grid.toRows)
def box30498_5_gram0_right : Option (Grid 12) := box30498_5_gram0_rightRows.map Grid.ofRows
theorem box30498_5_gram0_right_eq : splitChild? row30498Orientation.signs box30498_5_gram0_run0 0 0 2 10 (-112494026408898) true = box30498_5_gram0_right := by decide +kernel

theorem box30498_5_gram2_run : box30498_5_gram0_right.bind (run row30498Orientation.signs 0 0x0) = box30498_5_gram0_right :=
  run_from_zero row30498Orientation.signs 0 box30498_5_gram0_right

def box30498_5_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_5_gram0_right 0 0 5 10 (100682575136051) false).map Grid.toRows)
def box30498_5_gram2_left : Option (Grid 12) := box30498_5_gram2_leftRows.map Grid.ofRows
theorem box30498_5_gram2_left_eq : splitChild? row30498Orientation.signs box30498_5_gram0_right 0 0 5 10 (100682575136051) false = box30498_5_gram2_left := by decide +kernel

def box30498_5_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_5_gram0_right 0 0 5 10 (100682575136051) true).map Grid.toRows)
def box30498_5_gram2_right : Option (Grid 12) := box30498_5_gram2_rightRows.map Grid.ofRows
theorem box30498_5_gram2_right_eq : splitChild? row30498Orientation.signs box30498_5_gram0_right 0 0 5 10 (100682575136051) true = box30498_5_gram2_right := by decide +kernel

theorem box30498_5_gram3_run : box30498_5_gram2_left.bind (run row30498Orientation.signs 0 0x0) = box30498_5_gram2_left :=
  run_from_zero row30498Orientation.signs 0 box30498_5_gram2_left

def box30498_5_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_5_gram2_left 0 0 2 10 (-65738790323292) false).map Grid.toRows)
def box30498_5_gram3_left : Option (Grid 12) := box30498_5_gram3_leftRows.map Grid.ofRows
theorem box30498_5_gram3_left_eq : splitChild? row30498Orientation.signs box30498_5_gram2_left 0 0 2 10 (-65738790323292) false = box30498_5_gram3_left := by decide +kernel

def box30498_5_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_5_gram2_left 0 0 2 10 (-65738790323292) true).map Grid.toRows)
def box30498_5_gram3_right : Option (Grid 12) := box30498_5_gram3_rightRows.map Grid.ofRows
theorem box30498_5_gram3_right_eq : splitChild? row30498Orientation.signs box30498_5_gram2_left 0 0 2 10 (-65738790323292) true = box30498_5_gram3_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order12StressFaces
