module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part80.Row21932Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part80.Row21932Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 21932 on coherence interval 5

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box21932_5_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row21932Pattern row21932Cuts (205635062673177, 206004498580110)))).map Grid.toRows)
def box21932_5_start : Option (Grid 12) := box21932_5_startRows.map Grid.ofRows
theorem box21932_5_start_eq : (some (angleStart row21932Pattern row21932Cuts (205635062673177, 206004498580110))) = box21932_5_start := by decide +kernel

def box21932_5_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_5_start.bind (run row21932Orientation.signs 9 0x213032102153537173513251853194602130))).map Grid.toRows)
def box21932_5_gram0_run0 : Option (Grid 12) := box21932_5_gram0_run0Rows.map Grid.ofRows
theorem box21932_5_gram0_run0_eq : (box21932_5_start.bind (run row21932Orientation.signs 9 0x213032102153537173513251853194602130)) = box21932_5_gram0_run0 := by decide +kernel

theorem box21932_5_gram0_run : box21932_5_start.bind (run row21932Orientation.signs 9 0x213032102153537173513251853194602130) = box21932_5_gram0_run0 :=
  box21932_5_gram0_run0_eq

def box21932_5_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21932Orientation.signs box21932_5_gram0_run0 0 0 2 4 (-106031161999617) false).map Grid.toRows)
def box21932_5_gram0_left : Option (Grid 12) := box21932_5_gram0_leftRows.map Grid.ofRows
theorem box21932_5_gram0_left_eq : splitChild? row21932Orientation.signs box21932_5_gram0_run0 0 0 2 4 (-106031161999617) false = box21932_5_gram0_left := by decide +kernel

def box21932_5_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21932Orientation.signs box21932_5_gram0_run0 0 0 2 4 (-106031161999617) true).map Grid.toRows)
def box21932_5_gram0_right : Option (Grid 12) := box21932_5_gram0_rightRows.map Grid.ofRows
theorem box21932_5_gram0_right_eq : splitChild? row21932Orientation.signs box21932_5_gram0_run0 0 0 2 4 (-106031161999617) true = box21932_5_gram0_right := by decide +kernel

theorem box21932_5_gram14_run : box21932_5_gram0_right.bind (run row21932Orientation.signs 0 0x0) = box21932_5_gram0_right :=
  run_from_zero row21932Orientation.signs 0 box21932_5_gram0_right

def box21932_5_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21932Orientation.signs box21932_5_gram0_right 0 0 2 4 (-62507358118652) false).map Grid.toRows)
def box21932_5_gram14_left : Option (Grid 12) := box21932_5_gram14_leftRows.map Grid.ofRows
theorem box21932_5_gram14_left_eq : splitChild? row21932Orientation.signs box21932_5_gram0_right 0 0 2 4 (-62507358118652) false = box21932_5_gram14_left := by decide +kernel

def box21932_5_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21932Orientation.signs box21932_5_gram0_right 0 0 2 4 (-62507358118652) true).map Grid.toRows)
def box21932_5_gram14_right : Option (Grid 12) := box21932_5_gram14_rightRows.map Grid.ofRows
theorem box21932_5_gram14_right_eq : splitChild? row21932Orientation.signs box21932_5_gram0_right 0 0 2 4 (-62507358118652) true = box21932_5_gram14_right := by decide +kernel

theorem box21932_5_gram15_run : box21932_5_gram14_left.bind (run row21932Orientation.signs 0 0x0) = box21932_5_gram14_left :=
  run_from_zero row21932Orientation.signs 0 box21932_5_gram14_left

def box21932_5_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21932Orientation.signs box21932_5_gram14_left 0 0 1 2 (80448472648799) false).map Grid.toRows)
def box21932_5_gram15_left : Option (Grid 12) := box21932_5_gram15_leftRows.map Grid.ofRows
theorem box21932_5_gram15_left_eq : splitChild? row21932Orientation.signs box21932_5_gram14_left 0 0 1 2 (80448472648799) false = box21932_5_gram15_left := by decide +kernel

def box21932_5_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21932Orientation.signs box21932_5_gram14_left 0 0 1 2 (80448472648799) true).map Grid.toRows)
def box21932_5_gram15_right : Option (Grid 12) := box21932_5_gram15_rightRows.map Grid.ofRows
theorem box21932_5_gram15_right_eq : splitChild? row21932Orientation.signs box21932_5_gram14_left 0 0 1 2 (80448472648799) true = box21932_5_gram15_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order12StressFaces
