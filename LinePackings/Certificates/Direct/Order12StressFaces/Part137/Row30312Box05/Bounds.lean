module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30312Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30312Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 30312 on coherence interval 5

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box30312_5_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row30312Pattern row30312Cuts (205635062673177, 206004498580110)))).map Grid.toRows)
def box30312_5_start : Option (Grid 12) := box30312_5_startRows.map Grid.ofRows
theorem box30312_5_start_eq : (some (angleStart row30312Pattern row30312Cuts (205635062673177, 206004498580110))) = box30312_5_start := by decide +kernel

def box30312_5_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30312_5_start.bind (run row30312Orientation.signs 4 0x98a4a49898a46175))).map Grid.toRows)
def box30312_5_gram0_run0 : Option (Grid 12) := box30312_5_gram0_run0Rows.map Grid.ofRows
theorem box30312_5_gram0_run0_eq : (box30312_5_start.bind (run row30312Orientation.signs 4 0x98a4a49898a46175)) = box30312_5_gram0_run0 := by decide +kernel

theorem box30312_5_gram0_run : box30312_5_start.bind (run row30312Orientation.signs 4 0x98a4a49898a46175) = box30312_5_gram0_run0 :=
  box30312_5_gram0_run0_eq

def box30312_5_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30312Orientation.signs box30312_5_gram0_run0 0 0 1 6 (43664314766877) false).map Grid.toRows)
def box30312_5_gram0_left : Option (Grid 12) := box30312_5_gram0_leftRows.map Grid.ofRows
theorem box30312_5_gram0_left_eq : splitChild? row30312Orientation.signs box30312_5_gram0_run0 0 0 1 6 (43664314766877) false = box30312_5_gram0_left := by decide +kernel

def box30312_5_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30312Orientation.signs box30312_5_gram0_run0 0 0 1 6 (43664314766877) true).map Grid.toRows)
def box30312_5_gram0_right : Option (Grid 12) := box30312_5_gram0_rightRows.map Grid.ofRows
theorem box30312_5_gram0_right_eq : splitChild? row30312Orientation.signs box30312_5_gram0_run0 0 0 1 6 (43664314766877) true = box30312_5_gram0_right := by decide +kernel

theorem box30312_5_gram1_run : box30312_5_gram0_left.bind (run row30312Orientation.signs 0 0x0) = box30312_5_gram0_left :=
  run_from_zero row30312Orientation.signs 0 box30312_5_gram0_left

def box30312_5_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30312Orientation.signs box30312_5_gram0_left 0 0 5 11 (-112494026408898) false).map Grid.toRows)
def box30312_5_gram1_left : Option (Grid 12) := box30312_5_gram1_leftRows.map Grid.ofRows
theorem box30312_5_gram1_left_eq : splitChild? row30312Orientation.signs box30312_5_gram0_left 0 0 5 11 (-112494026408898) false = box30312_5_gram1_left := by decide +kernel

def box30312_5_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30312Orientation.signs box30312_5_gram0_left 0 0 5 11 (-112494026408898) true).map Grid.toRows)
def box30312_5_gram1_right : Option (Grid 12) := box30312_5_gram1_rightRows.map Grid.ofRows
theorem box30312_5_gram1_right_eq : splitChild? row30312Orientation.signs box30312_5_gram0_left 0 0 5 11 (-112494026408898) true = box30312_5_gram1_right := by decide +kernel

theorem box30312_5_gram3_run : box30312_5_gram1_right.bind (run row30312Orientation.signs 0 0x0) = box30312_5_gram1_right :=
  run_from_zero row30312Orientation.signs 0 box30312_5_gram1_right

def box30312_5_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30312Orientation.signs box30312_5_gram1_right 0 0 1 6 (-33936100210647) false).map Grid.toRows)
def box30312_5_gram3_left : Option (Grid 12) := box30312_5_gram3_leftRows.map Grid.ofRows
theorem box30312_5_gram3_left_eq : splitChild? row30312Orientation.signs box30312_5_gram1_right 0 0 1 6 (-33936100210647) false = box30312_5_gram3_left := by decide +kernel

def box30312_5_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30312Orientation.signs box30312_5_gram1_right 0 0 1 6 (-33936100210647) true).map Grid.toRows)
def box30312_5_gram3_right : Option (Grid 12) := box30312_5_gram3_rightRows.map Grid.ofRows
theorem box30312_5_gram3_right_eq : splitChild? row30312Orientation.signs box30312_5_gram1_right 0 0 1 6 (-33936100210647) true = box30312_5_gram3_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order12StressFaces
