module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part120.Row27758Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part120.Row27758Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 27758 on coherence interval 5

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box27758_5_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row27758Pattern row27758Cuts (205635062673177, 206004498580110)))).map Grid.toRows)
def box27758_5_start : Option (Grid 12) := box27758_5_startRows.map Grid.ofRows
theorem box27758_5_start_eq : (some (angleStart row27758Pattern row27758Cuts (205635062673177, 206004498580110))) = box27758_5_start := by decide +kernel

def box27758_5_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_5_start.bind (run row27758Orientation.signs 5 0x21303210b39891538531))).map Grid.toRows)
def box27758_5_gram0_run0 : Option (Grid 12) := box27758_5_gram0_run0Rows.map Grid.ofRows
theorem box27758_5_gram0_run0_eq : (box27758_5_start.bind (run row27758Orientation.signs 5 0x21303210b39891538531)) = box27758_5_gram0_run0 := by decide +kernel

theorem box27758_5_gram0_run : box27758_5_start.bind (run row27758Orientation.signs 5 0x21303210b39891538531) = box27758_5_gram0_run0 :=
  box27758_5_gram0_run0_eq

def box27758_5_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_5_gram0_run0 0 0 4 6 (-114756288986715) false).map Grid.toRows)
def box27758_5_gram0_left : Option (Grid 12) := box27758_5_gram0_leftRows.map Grid.ofRows
theorem box27758_5_gram0_left_eq : splitChild? row27758Orientation.signs box27758_5_gram0_run0 0 0 4 6 (-114756288986715) false = box27758_5_gram0_left := by decide +kernel

def box27758_5_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_5_gram0_run0 0 0 4 6 (-114756288986715) true).map Grid.toRows)
def box27758_5_gram0_right : Option (Grid 12) := box27758_5_gram0_rightRows.map Grid.ofRows
theorem box27758_5_gram0_right_eq : splitChild? row27758Orientation.signs box27758_5_gram0_run0 0 0 4 6 (-114756288986715) true = box27758_5_gram0_right := by decide +kernel

theorem box27758_5_gram20_run : box27758_5_gram0_right.bind (run row27758Orientation.signs 0 0x0) = box27758_5_gram0_right :=
  run_from_zero row27758Orientation.signs 0 box27758_5_gram0_right

def box27758_5_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_5_gram0_right 0 0 1 9 (127459561297800) false).map Grid.toRows)
def box27758_5_gram20_left : Option (Grid 12) := box27758_5_gram20_leftRows.map Grid.ofRows
theorem box27758_5_gram20_left_eq : splitChild? row27758Orientation.signs box27758_5_gram0_right 0 0 1 9 (127459561297800) false = box27758_5_gram20_left := by decide +kernel

def box27758_5_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_5_gram0_right 0 0 1 9 (127459561297800) true).map Grid.toRows)
def box27758_5_gram20_right : Option (Grid 12) := box27758_5_gram20_rightRows.map Grid.ofRows
theorem box27758_5_gram20_right_eq : splitChild? row27758Orientation.signs box27758_5_gram0_right 0 0 1 9 (127459561297800) true = box27758_5_gram20_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order12StressFaces
